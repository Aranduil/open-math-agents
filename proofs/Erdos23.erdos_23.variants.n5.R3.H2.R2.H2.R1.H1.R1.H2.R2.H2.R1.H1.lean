import OMAReductions.R_Erdos23_erdos_23_variants_n5_R3_H2_R2_H2_R1_H1_R1_H2_R2_H2_R1

-- Step Erdos23.erdos_23.variants.n5.R3.H2.R2.H2.R1.H1.R1.H2.R2.H2.R1.H1: hypothesis H1 of reduction Erdos23.erdos_23.variants.n5.R3.H2.R2.H2.R1.H1.R1.H2.R2.H2.R1
-- 8-vertex flag-algebra / packed-integer Lean verification framework adapted from PR #271492 by @lastguru-net.
-- Dual certificate for `m = 90` (`edges G = 180`, `.density 180` + `.lower 180`, 4-roots `32` and `48`) computed by our swarm.

/-!
## A cut of cost at most 25 for triangle-free graphs on 25 vertices with exactly 90 edges

This closes hypothesis `H1` (`A = 180`, `m = 90`) using the packed-integer
8-vertex flag-algebra verification engine adapted from PR #271492 by
`@lastguru-net`, with `Rule.density` set to `180` instead of `200`.

Assume every cut loses at least 26 edges (`52 ≤ loss G c`). Combine 195
six-vertex-rooted inequalities across all 38 six-vertex roots (25 `.density 180`,
13 `.lower 180`, 71 `.cut`, 86 `.square`) with 18 rank-1 Gram factors on the
four-vertex root with one edge (`r = 32`) and 17 rank-1 Gram factors on the
four-vertex root with two incident edges (`r = 48`). Every one of the 410
triangle-free eight-vertex types receives a strictly negative packed-integer
coefficient (`max = -4,189,422,436 < 0` at `bits = 62`), contradicting the
existence of an eight-vertex induced subgraph.
-/

open scoped BigOperators Classical
open Finset
namespace E23Certificate
variable {gate : ℤ → Prop}

abbrev Mat (n : ℕ) := Fin n → Fin n → Bool

noncomputable def sample {V : Type} (G : SimpleGraph V) {n : ℕ} (a : Fin n → V) : Mat n :=
  fun i j => decide (G.Adj (a i) (a j))

def on {n m : ℕ} (A : Mat n) (p : Fin m → Fin n) : Mat m := fun i j => A (p i) (p j)

noncomputable def loss {V : Type} [Fintype V] (G : SimpleGraph V) (c : V → Bool) : ℤ :=
  ∑ u, ∑ v, if G.Adj u v ∧ c u = c v then 1 else 0

noncomputable def edges {V : Type} [Fintype V] (G : SimpleGraph V) : ℤ :=
  ∑ u, ∑ v, if G.Adj u v then 1 else 0

lemma sum_append {V : Type} [Fintype V] {k r : ℕ} (f : (Fin (k+r) → V) → ℤ) :
    ∑ a, f a = ∑ p : Fin k → V, ∑ q : Fin r → V, f (Fin.append p q) := by
  rw [← (Fin.appendEquiv k r).sum_comp f, Fintype.sum_prod_type]
  rfl

lemma sum_two {V : Type} [Fintype V] (f : V → V → ℤ) :
    ∑ q : Fin 2 → V, f (q 0) (q 1) = ∑ u, ∑ v, f u v := by
  rw [← Fintype.sum_prod_type (f := fun z : V × V => f z.1 z.2)]
  exact (finTwoArrowEquiv V).sum_comp (fun z : V × V => f z.1 z.2)

def Good {n : ℕ} (a : Mat n) : Prop :=
  (∀ i, a i i = false) ∧ (∀ i j, a i j = a j i) ∧
  (∀ i j k, a i j = true → a i k = true → a j k = false)

def Reindex {n : ℕ} (a b : Mat n) := ∃ σ : Equiv.Perm (Fin n), on a σ = b

lemma reindex_trans {n : ℕ} {a b c : Mat n} (ab : Reindex a b) (bc : Reindex b c) : Reindex a c := by
  obtain ⟨p,hp⟩ := ab
  obtain ⟨q,hq⟩ := bc
  refine ⟨q.trans p, ?_⟩
  change on (on a p) q = c
  rwa [hp]

lemma good_on {n k : ℕ} {A : Mat n} (h : Good A) (p : Fin k → Fin n) : Good (on A p) :=
  ⟨fun i => h.1 (p i), fun i j => h.2.1 (p i) (p j),
    fun i j k => h.2.2 (p i) (p j) (p k)⟩

lemma good_sample {V : Type} {G : SimpleGraph V} (hG : G.CliqueFree 3)
    {n : ℕ} (a : Fin n → V) : Good (sample G a) := by
  classical
  refine ⟨fun i => by simp [sample], fun i j => by rw [sample, sample, SimpleGraph.adj_comm], ?_⟩
  intro i j k hij hik
  simp only [sample, decide_eq_true_eq] at hij hik
  simp only [sample, decide_eq_false_iff_not]
  intro hjk
  exact hG {a i,a j,a k} (SimpleGraph.is3Clique_triple_iff.mpr ⟨hij,hik,hjk⟩)

def fastBit (e i : ℕ) : Bool := decide (e / 2^i % 2 = 1)

lemma fastBit_eq (e i : ℕ) : fastBit e i = e.testBit i :=
  Nat.testBit_eq_decide_div_mod_eq.symm

def traceCode {n : ℕ} (a : Fin n → Bool) : ℕ :=
  (List.finRange n).foldr (fun i z => z * 2 + (if a i then 1 else 0)) 0

def newVertex {n : ℕ} (A : Mat n) (nb : Fin n → Bool) : Mat (n+1) :=
  fun i j => Fin.lastCases (Fin.lastCases false nb j)
    (fun u => Fin.lastCases (nb u) (A u) j) i

@[simp] lemma newVertex_org_org {n : ℕ} (A : Mat n) (nb : Fin n → Bool) (x y : Fin n) :
    newVertex A nb x.castSucc y.castSucc = A x y := by simp [newVertex]

@[simp] lemma newVertex_last_org {n : ℕ} (A : Mat n) (nb : Fin n → Bool) (x : Fin n) :
    newVertex A nb (Fin.last n) x.castSucc = nb x := by simp [newVertex]

@[simp] lemma newVertex_org_last {n : ℕ} (A : Mat n) (nb : Fin n → Bool) (x : Fin n) :
    newVertex A nb x.castSucc (Fin.last n) = nb x := by simp [newVertex]

@[simp] lemma newVertex_last_last {n : ℕ} (A : Mat n) (nb : Fin n → Bool) :
    newVertex A nb (Fin.last n) (Fin.last n) = false := by simp [newVertex]

def freezeLast {n : ℕ} (p : Equiv.Perm (Fin n)) : Equiv.Perm (Fin (n+1)) where
  toFun := Fin.lastCases (Fin.last n) (fun u => (p u).castSucc)
  invFun := Fin.lastCases (Fin.last n) (fun u => (p.symm u).castSucc)
  left_inv := Fin.lastCases (by simp) (fun i => by simp)
  right_inv := Fin.lastCases (by simp) (fun i => by simp)

lemma extend_reindex {n : ℕ} {A : Mat (n+1)} (hA : Good A) {x : Mat n}
    (hi : Reindex (on A Fin.castSucc) x) :
    ∃ b : Fin n → Bool, Reindex A (newVertex x b) ∧ Good (newVertex x b) := by
  obtain ⟨p, hp⟩ := hi
  let b (u : Fin n) : Bool := A (p u).castSucc (Fin.last n)
  have he : on A (freezeLast p) = newVertex x b := by
    funext u v
    refine Fin.lastCases (motive := fun u => on A (freezeLast p) u v = newVertex x b u v) ?_ (fun u => ?_) u
    · refine Fin.lastCases (motive := fun v => on A (freezeLast p) (Fin.last n) v = newVertex x b (Fin.last n) v) ?_ (fun v => ?_) v
      · simpa [on,freezeLast] using hA.1 (Fin.last n)
      · simpa [on,freezeLast,b] using hA.2.1 (Fin.last n) (p v).castSucc
    · refine Fin.lastCases (motive := fun v => on A (freezeLast p) u.castSucc v = newVertex x b u.castSucc v) ?_ (fun v => ?_) v
      · simp [on,freezeLast,b]
      · have hv := congrFun (congrFun hp u) v
        simpa [on,freezeLast] using hv
  exact ⟨b, ⟨freezeLast p, he⟩, he ▸ good_on hA (freezeLast p)⟩

/-- Checked transition tables encode images of the vertices, not unverified
    claims that two graph numbers are isomorphic. -/
def jumpAt (n : ℕ) (js : Array ℕ) (i s : ℕ) : ℕ :=
  let r := js[i]?.getD 0
  if n < 7 then (r / 2 ^ (s * (4*n + 16))) % (2 ^ (4*n + 16))
  else
    -- A byte below 128 gives a forbidden edge. Otherwise it indexes
    -- a permutation and target stored after the row of mask bytes.
    let d := r / 2^(8*s) % 256
    if d < 128 then d else
      let w := if n = 7 then 35 else 41
      (r / 2^((if n = 7 then 512 else 1024) + (d-128)*w)) % 2^w

def targetAt (n : ℕ) (j : ℕ) : ℕ := j / 2 ^ (4*n)

def imageAt {n : ℕ} (j : ℕ) [NeZero n] (i : Fin n) : Fin n :=
  Fin.ofNat n ((j / 2 ^ (4*i.val)) % 16)

def injTest {n : ℕ} (f : Fin n → Fin n) : Bool :=
  (List.finRange n).all (fun i => (List.finRange n).all (fun j => (f i != f j) || i == j))

lemma injTest_sound {n : ℕ} {f : Fin n → Fin n}
    (h : injTest f = true) : Function.Injective f := by
  simp only [injTest, List.all_eq_true, List.mem_finRange, forall_const] at h
  intro i j eq
  simpa [eq] using h i j

def independenceTest {n : ℕ} (a : Mat n) (s : Fin n → Bool) : Bool :=
  (List.finRange n).all (fun i => (List.finRange n).all (fun j => !(s i && s j && a i j)))

lemma independence_of_good {n : ℕ} {a : Mat n} {s : Fin n → Bool}
    (h : Good (newVertex a s)) : independenceTest a s = true := by
  simp only [independenceTest,List.all_eq_true,List.mem_finRange,forall_const]
  intro i j
  have hno : s i = true → s j = true → a i j = false := by
    simpa using h.2.2 (Fin.last n) i.castSucc j.castSucc
  grind

lemma traceCode_cons {n : ℕ} (b : Bool) (a : Fin n → Bool) :
    traceCode (Fin.cons b a) = Nat.bit b (traceCode a) := by
  cases b <;> simp [traceCode, List.finRange_succ, List.foldr_map, Nat.bit, Nat.mul_comm]

lemma traceCode_lt {n : ℕ} (a : Fin n → Bool) : traceCode a < 2 ^ n := by
  induction n with
  | zero => simp [traceCode]
  | succ n ih =>
    rw [← Fin.cons_self_tail a, traceCode_cons]
    exact Nat.bit_lt_two_pow_succ_iff.mpr (ih (Fin.tail a))

lemma traceCode_testBit {n : ℕ} (a : Fin n → Bool) (i : Fin n) :
    (traceCode a).testBit i = a i := by
  induction n with
  | zero => exact i.elim0
  | succ n ih =>
    rw [← Fin.cons_self_tail a, traceCode_cons]
    refine Fin.cases ?_ (fun j => ?_) i
    · simp
    · exact (Nat.testBit_bit_succ j.val (a 0) (traceCode (Fin.tail a))).trans (ih _ _)

def scan (test : ℕ → Bool) (start len : ℕ) : Bool :=
  (List.range len).all (fun j => test (start+j))

lemma scan_cat {t : ℕ → Bool} {s m n : ℕ}
    (h₁ : scan t s m = true) (h₂ : scan t (s+m) n = true) : scan t s (m+n) = true := by
  simp only [scan,List.all_eq_true,List.mem_range] at *
  intro j hj
  by_cases h : j < m
  · exact h₁ j h
  · rw [show s+j = s+m+(j-m) by omega]
    exact h₂ (j-m) (by omega)

def tri (n : ℕ) : ℕ := n.choose 2

def pos (i j : ℕ) : ℕ := tri (max i j) + min i j

def colex (n e : ℕ) : Mat n := fun i j =>
  if i = j then false else fastBit e (pos i.val j.val)

lemma pos_lt {n i j : ℕ} (hi : i < n) (hj : j < n) (hne : i ≠ j) : pos i j < tri n := by
  have hw : max i j + 1 ≤ n := by omega
  have ht := Nat.choose_le_choose 2 hw
  rw [Nat.choose_succ_succ, Nat.choose_one_right] at ht
  have hm : min i j < max i j := by omega
  have hh : (max i j).choose 2 + max i j ≤ n.choose 2 := by
    simpa only [Nat.add_comm,Nat.reduceSucc] using ht
  exact lt_of_lt_of_le (Nat.add_lt_add_left hm ((max i j).choose 2)) hh

def appendCode (n e s : ℕ) : ℕ := e + 2^(tri n)*s

lemma read_append {n e : ℕ} (he : e < 2^(tri n)) (s : ℕ) :
    colex (n+1) (appendCode n e s) = newVertex (colex n e) (fun u => fastBit s u) := by
  have hP : appendCode n e s = (s <<< tri n) ||| e := by
    rw [←Nat.shiftLeft_add_eq_or_of_lt he, Nat.shiftLeft_eq]
    unfold appendCode
    ac_rfl
  funext u v
  refine Fin.lastCases (motive := fun u => colex (n+1) (appendCode n e s) u v =
      newVertex (colex n e) (fun u => fastBit s u) u v) ?_ (fun u => ?_) u
  · refine Fin.lastCases (motive := fun v => colex (n+1) (appendCode n e s) (Fin.last n) v =
      newVertex (colex n e) (fun u => fastBit s u) (Fin.last n) v) ?_ (fun v => ?_) v
    · simp [colex]
    · have hne : Fin.last n ≠ v.castSucc := (Fin.castSucc_ne_last _).symm
      simp only [colex, hne, if_false, newVertex_last_org, Fin.val_last, Fin.val_castSucc]
      rw [fastBit_eq,fastBit_eq,hP, Nat.testBit_or,Nat.testBit_shiftLeft]
      have hp : pos n v.val = tri n + v.val := by simp [pos]
      rw [hp, Nat.add_sub_cancel_left]
      have hev : e.testBit (tri n + v.val) = false := by
        rw [Nat.testBit_eq_decide_div_mod_eq, Nat.div_eq_of_lt]
        · rfl
        · exact he.trans_le (Nat.pow_le_pow_right (by decide) (Nat.le_add_right ..))
      simp [hev]
  · refine Fin.lastCases (motive := fun v => colex (n+1) (appendCode n e s) u.castSucc v =
      newVertex (colex n e) (fun u => fastBit s u) u.castSucc v) ?_ (fun v => ?_) v
    · have hne : u.castSucc ≠ Fin.last n := Fin.castSucc_ne_last _
      simp only [colex, hne, if_false, newVertex_org_last, Fin.val_last, Fin.val_castSucc]
      rw [fastBit_eq,fastBit_eq,hP,Nat.testBit_or,Nat.testBit_shiftLeft]
      have hp : pos u.val n = tri n + u.val := by simp [pos]
      rw [hp,Nat.add_sub_cancel_left]
      have hev : e.testBit (tri n+u.val) = false := by
        rw [Nat.testBit_eq_decide_div_mod_eq,Nat.div_eq_of_lt]
        · rfl
        · exact he.trans_le (Nat.pow_le_pow_right (by decide) (Nat.le_add_right ..))
      simp [hev]
    · by_cases h : u=v
      · subst v; simp [colex]
      · have hh := pos_lt u.isLt v.isLt (fun h' => h (Fin.ext h'))
        simp only [colex,Fin.castSucc_inj,h,if_false,newVertex_org_org,Fin.val_castSucc]
        rw [fastBit_eq,fastBit_eq,hP,Nat.testBit_or,Nat.testBit_shiftLeft]
        simp [show ¬tri n ≤ pos u.val v.val by omega]

def checkUpper (n a b : ℕ) (f : Fin n → Fin n) : Bool :=
  (List.finRange n).all (fun i => (List.finRange n).all (fun j =>
    if i < j then colex n a (f i) (f j) == colex n b i j else true))

lemma checkUpper_sound {n a b : ℕ} {f : Fin n → Fin n} (h : checkUpper n a b f = true) :
    on (colex n a) f = colex n b := by
  have hsym (x : ℕ) (i j : Fin n) : colex n x i j = colex n x j i := by
    simp [colex,pos,min_comm,max_comm,eq_comm]
  funext i j
  change colex n a (f i) (f j) = colex n b i j
  simp only [checkUpper,List.all_eq_true,List.mem_finRange,forall_const] at h
  by_cases hh : i < j
  · simpa only [hh,if_true,beq_iff_eq] using h i j
  · by_cases hw : i = j
    · subst j; simp [colex]
    · have hq : j < i := lt_of_le_of_ne (le_of_not_gt hh) (Ne.symm hw)
      rw [hsym a,hsym b]
      simpa only [hq,if_true,beq_iff_eq] using h j i

def fastChecked (n : ℕ) (ar arr js : Array ℕ) (i s : ℕ) : Bool :=
  if h : i < ar.size then
   let a := ar[i]'h
   if independenceTest (colex n a) (fun u => fastBit s u) then
     let j := jumpAt (n+1) js i s
     let t := targetAt (n+1) j
     let f := imageAt (n := n+1) j
     (t < arr.size) && injTest f && checkUpper (n+1) (appendCode n a s) arr[t]! f
   else true
  else true

lemma colex_cover_step {n : ℕ} (ar arr js : Array ℕ)
    (hr : ∀ i : Fin ar.size, ar[i] < 2^(tri n))
    (old : ∀ A : Mat n, Good A → ∃ i : Fin ar.size, Reindex A (colex n ar[i]))
    (ch : scan (fun i => scan (fastChecked n ar arr js i) 0 (2^n)) 0 ar.size = true) :
    ∀ A : Mat (n+1), Good A → ∃ i : Fin arr.size, Reindex A (colex (n+1) arr[i]) := by
  intro A hA
  obtain ⟨i,hi⟩ := old (on A Fin.castSucc) (good_on hA Fin.castSucc)
  obtain ⟨s,hs,hg⟩ := extend_reindex hA hi
  simp only [scan,List.all_eq_true,List.mem_range,zero_add] at ch
  have hcheck := ch i.val i.isLt (traceCode s) (traceCode_lt s)
  have he (u : Fin n) : fastBit (traceCode s) u = s u :=
    (fastBit_eq _ _).trans (traceCode_testBit s u)
  have ha : independenceTest (colex n ar[i.val]) s = true := independence_of_good hg
  simp only [fastChecked,dif_pos i.isLt] at hcheck
  rw [show (fun u : Fin n => fastBit (traceCode s) u) = s from funext he, ha] at hcheck
  let j := jumpAt (n+1) js i.val (traceCode s)
  change ((decide (targetAt (n+1) j < arr.size) && injTest (imageAt (n := n+1) j)) &&
    checkUpper (n+1) (appendCode n ar[i.val] (traceCode s)) arr[targetAt (n+1) j]! (imageAt j)) = true at hcheck
  have hpair := Bool.and_eq_true_iff.mp hcheck
  have hinj := Bool.and_eq_true_iff.mp hpair.1
  have ht := of_decide_eq_true hinj.1
  have hp := hinj.2
  have heq := hpair.2
  let p := Equiv.ofBijective (imageAt (n := n+1) j)
    ⟨injTest_sound hp,Finite.surjective_of_injective (injTest_sound hp)⟩
  refine ⟨⟨targetAt (n+1) j,ht⟩, reindex_trans hs ⟨p,?_⟩⟩
  have hq := checkUpper_sound heq
  have hh : ar[i.val] < 2 ^ tri n := hr i
  rw [read_append hh (traceCode s)] at hq
  simp only [he] at hq
  exact hq.trans (congrArg (colex (n+1)) (getElem!_pos arr (targetAt (n+1) j) ht))

def cr0 : Array ℕ := #[
  0
]

def cr1 : Array ℕ := #[
  0
]

def cj1 : Array ℕ := #[
  0x0
]

def cr2 : Array ℕ := #[
  0, 1
]

def cj2 : Array ℕ := #[
  0x110000010
]

def cr3 : Array ℕ := #[
  0, 4, 6
]

def cj3 : Array ℕ := #[
  0x2210000121000012010000210,
  0x212000020210001102
]

def cr4 : Array ℕ := #[
  0, 32, 48, 56, 12, 44, 30
]

def cj4 : Array ℕ := #[
  0x3321000023210000232010001321000023102000131200001302100003210,
  0x532100002231000053120000213200004321000012130,
  0x3231000063210000521300005203100022103
]

def cr5 : Array ℕ := #[
  0, 512, 768, 896, 960, 224, 672, 736, 160, 504, 432, 496, 368, 236
]

def cj5 : Array ℕ := #[
  0x443210000343210000343201000243210000343102000243120000243021000143210000342103000242130000242031000142310000241032000141320000140321000043210,
  0x743210000643210000643201000234210000742310000642310000642301000224310000543210000843210000843201000132410,
  0x734021000334210000b43210000a43210000c43210000632410000c43120000631420000534021000232140,
  0x434210000943210000b34210000b34201000732410000b34102000731420000730421000332104,
  0xc32410000000000000c31420000000000000532140000000000000000000000c20431000523041000c10432000513042000502143000832104,
  0xb31420000000000000732140000000000000000000000b20431000723041000d43210000c31240000c20341000632104,
  0x932410000000000000000000000000000000b32104000000000000000000000000000000b23104000910432000b10324000b01324000a32104
]

def cr6 : Array ℕ := #[
  0, 16384, 24576, 28672, 30720, 31744, 6656, 24064, 7680, 20992, 23040, 4608, 13056, 11008, 15104, 14208,
  15232, 20224, 3840, 12032, 16128, 16256, 16320, 12000, 22176, 2272, 10464, 7904, 18080, 3296, 11488, 7840,
  6816, 7672, 5616, 6648, 3440, 1184
]

def cj6 : Array ℕ := #[
  0x55432100004543210000454320100035432100004543102000354312000035430210002543210000454210300035421300003542031000254231000035410320002541320000254032100015432100004532104000353214000035320410002532410000353104200025314200002530421000153421000035210430002521430000252043100015243100002510432000151432000015043210000543210,
  0x7543210000a543210000a5432010009543210000a5431020009543120000954302100024532100007534210000a534210000a5342010009534210000a534102000953412000095340210002354210000854321000065432100006543201000b5432100006543102000b543120000b5430210001435210,
  0x11543210000a451320000a45032100034532100014543210000e543210000e543201000c5432100013543210000d543210000d54320100094352100013542310000d542310000d54230100094253100012543210000645132000064503210002432510,
  0x7450321000445321000155432100010543210000f543210000e453210000f543120000e4531200013453021000a435210000f542130000e4521300013452031000a4253100013451032000a41532000084503210003432150,
  0x54532100016543210001545321000154532010014453210001545310200144531200014453021000743521000154521030014452130001445203100074253100014451032000741532000074053210004432105,
  0x13435210000000000000000000000000000000001342531000000000000000000000000000000000084325100000000000000000000000000000000000000000001e543210001a543210001a5432010012435210001e542310001a542310001a5423010012425310001d543210001954321000195432010006432105,
  0x18543210000e42531000000000000000000000001c543210000a43251000000000000000000000000000000000000000000018534120000e315420001c534120000a341520001f5432100020543210001a354120000d423510001a453210000d31452000192450310009432150,
  0x14425310000000000000000000000000000000000743251000000000000000000000000000000000000000000017543210001843512000184350210011435210001b543210001f452310001f4523010013423510001e453210001c341502001c340512000a432105,
  0x1c453201000d43521000000000000000000000001c452301000d42531000000000000000000000001915324000064325100000000000000000000000000000000000000000001c351402000d31542000192541300006341520001c251403000d21543000193541200006241530001945321000061325400025543210000b432150,
  0x16435210000000000000000000000000000000000000000000000000000000000000000000000000154321050000000000000000000000000000000000000000000000000000000000000000000000001534210500215432100023543210002354320100174325100023543102001743152000174305210010432105,
  0x174350210010435210000000000000000000000000000000000000000000000000000000000000001e435021000e432150000000000000000000000000000000000000000000000000000000000000001e345021000e34215000172150430010215430001e215043000e214350001e125043000e124350001d435021000c432150,
  0x1543521000000000000000000000000000000000000000000000000000000000000000000000000014432150000000000000000000000000000000000000000000000000000000000000001b435021000f432150002335421000172140530022543210001842315000225431200018413250001e430521000e432105,
  0xf43521000000000000000000000000000000000000000000000000000001f43152000000000000013432150000000000000000000000000000000000000000000000000000000000000001f34052100133420510022453210001e214053001e203154001c4231500024543210001a341520001a430521000d432105,
  0x1b432150000000000000000000000000000000001b423051000000000000000000000000000000001f43210500000000000000000000000000000000000000000000000000001b3140520000000000001f34120500000000000000000000001b204153001f240315001b103254001f130425001f0214350020432105
]

lemma ccover0 : ∀ A : Mat 0, Good A → ∃ i : Fin cr0.size, Reindex A (colex 0 cr0[i]) := by
  intro A _
  exact ⟨⟨0,by decide +kernel⟩, Equiv.refl _, funext fun i => i.elim0⟩

def CVerify1 (i : ℕ) : Bool := scan (fastChecked 0 cr0 cr1 cj1 i) 0 (2^0)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
lemma cchecked1 : scan CVerify1 0 cr0.size = true := by
  have cblock1_0 : scan CVerify1 0 1 = true := by decide +kernel
  change scan CVerify1 0 1 = true
  exact cblock1_0

lemma ccover1 : ∀ A : Mat 1, Good A → ∃ i : Fin cr1.size, Reindex A (colex 1 cr1[i]) := by
  exact colex_cover_step cr0 cr1 cj1 (by decide +kernel) ccover0 cchecked1

def CVerify2 (i : ℕ) : Bool := scan (fastChecked 1 cr1 cr2 cj2 i) 0 (2^1)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
lemma cchecked2 : scan CVerify2 0 cr1.size = true := by
  have cblock2_0 : scan CVerify2 0 1 = true := by decide +kernel
  change scan CVerify2 0 1 = true
  exact cblock2_0

lemma ccover2 : ∀ A : Mat 2, Good A → ∃ i : Fin cr2.size, Reindex A (colex 2 cr2[i]) := by
  exact colex_cover_step cr1 cr2 cj2 (by decide +kernel) ccover1 cchecked2

def CVerify3 (i : ℕ) : Bool := scan (fastChecked 2 cr2 cr3 cj3 i) 0 (2^2)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
lemma cchecked3 : scan CVerify3 0 cr2.size = true := by
  have cblock3_0 : scan CVerify3 0 1 = true := by decide +kernel
  have cblock3_1 : scan CVerify3 1 1 = true := by decide +kernel
  change scan CVerify3 0 2 = true
  exact scan_cat (m := 1) (n := 1) cblock3_0 (cblock3_1)

lemma ccover3 : ∀ A : Mat 3, Good A → ∃ i : Fin cr3.size, Reindex A (colex 3 cr3[i]) := by
  exact colex_cover_step cr2 cr3 cj3 (by decide +kernel) ccover2 cchecked3

def CVerify4 (i : ℕ) : Bool := scan (fastChecked 3 cr3 cr4 cj4 i) 0 (2^3)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
lemma cchecked4 : scan CVerify4 0 cr3.size = true := by
  have cblock4_0 : scan CVerify4 0 1 = true := by decide +kernel
  have cblock4_1 : scan CVerify4 1 1 = true := by decide +kernel
  have cblock4_2 : scan CVerify4 2 1 = true := by decide +kernel
  change scan CVerify4 0 3 = true
  exact scan_cat (m := 1) (n := 2) cblock4_0 (scan_cat (m := 1) (n := 1) cblock4_1 (cblock4_2))

lemma ccover4 : ∀ A : Mat 4, Good A → ∃ i : Fin cr4.size, Reindex A (colex 4 cr4[i]) := by
  exact colex_cover_step cr3 cr4 cj4 (by decide +kernel) ccover3 cchecked4

def CVerify5 (i : ℕ) : Bool := scan (fastChecked 4 cr4 cr5 cj5 i) 0 (2^4)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
lemma cchecked5 : scan CVerify5 0 cr4.size = true := by
  have cblock5_0 : scan CVerify5 0 1 = true := by decide +kernel
  have cblock5_1 : scan CVerify5 1 1 = true := by decide +kernel
  have cblock5_2 : scan CVerify5 2 1 = true := by decide +kernel
  have cblock5_3 : scan CVerify5 3 1 = true := by decide +kernel
  have cblock5_4 : scan CVerify5 4 1 = true := by decide +kernel
  have cblock5_5 : scan CVerify5 5 1 = true := by decide +kernel
  have cblock5_6 : scan CVerify5 6 1 = true := by decide +kernel
  change scan CVerify5 0 7 = true
  exact scan_cat (m := 1) (n := 6) cblock5_0 (scan_cat (m := 1) (n := 5) cblock5_1 (scan_cat (m := 1) (n := 4) cblock5_2 (scan_cat (m := 1) (n := 3) cblock5_3 (scan_cat (m := 1) (n := 2) cblock5_4 (scan_cat (m := 1) (n := 1) cblock5_5 (cblock5_6))))))

lemma ccover5 : ∀ A : Mat 5, Good A → ∃ i : Fin cr5.size, Reindex A (colex 5 cr5[i]) := by
  exact colex_cover_step cr4 cr5 cj5 (by decide +kernel) ccover4 cchecked5

def CVerify6 (i : ℕ) : Bool := scan (fastChecked 5 cr5 cr6 cj6 i) 0 (2^5)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
lemma cchecked6 : scan CVerify6 0 cr5.size = true := by
  have cblock6_0 : scan CVerify6 0 1 = true := by decide +kernel
  have cblock6_1 : scan CVerify6 1 1 = true := by decide +kernel
  have cblock6_2 : scan CVerify6 2 1 = true := by decide +kernel
  have cblock6_3 : scan CVerify6 3 1 = true := by decide +kernel
  have cblock6_4 : scan CVerify6 4 1 = true := by decide +kernel
  have cblock6_5 : scan CVerify6 5 1 = true := by decide +kernel
  have cblock6_6 : scan CVerify6 6 1 = true := by decide +kernel
  have cblock6_7 : scan CVerify6 7 1 = true := by decide +kernel
  have cblock6_8 : scan CVerify6 8 1 = true := by decide +kernel
  have cblock6_9 : scan CVerify6 9 1 = true := by decide +kernel
  have cblock6_10 : scan CVerify6 10 1 = true := by decide +kernel
  have cblock6_11 : scan CVerify6 11 1 = true := by decide +kernel
  have cblock6_12 : scan CVerify6 12 1 = true := by decide +kernel
  have cblock6_13 : scan CVerify6 13 1 = true := by decide +kernel
  change scan CVerify6 0 14 = true
  exact scan_cat (m := 1) (n := 13) cblock6_0 (scan_cat (m := 1) (n := 12) cblock6_1 (scan_cat (m := 1) (n := 11) cblock6_2 (scan_cat (m := 1) (n := 10) cblock6_3 (scan_cat (m := 1) (n := 9) cblock6_4 (scan_cat (m := 1) (n := 8) cblock6_5 (scan_cat (m := 1) (n := 7) cblock6_6 (scan_cat (m := 1) (n := 6) cblock6_7 (scan_cat (m := 1) (n := 5) cblock6_8 (scan_cat (m := 1) (n := 4) cblock6_9 (scan_cat (m := 1) (n := 3) cblock6_10 (scan_cat (m := 1) (n := 2) cblock6_11 (scan_cat (m := 1) (n := 1) cblock6_12 (cblock6_13)))))))))))))

lemma ccover6 : ∀ A : Mat 6, Good A → ∃ i : Fin cr6.size, Reindex A (colex 6 cr6[i]) := by
  exact colex_cover_step cr5 cr6 cj6 (by decide +kernel) ccover5 cchecked6

end E23Certificate

/- Splitting and symmetrising the sum over ordered tuples of distinct vertices. -/
open scoped Classical BigOperators
open Finset
namespace E23Certificate
variable {gate : ℤ → Prop}

lemma inj_append_pair {V : Type} [Fintype V] [DecidableEq V] {k : ℕ} (p : Fin k → V) (u v : V) :
    Function.Injective (Fin.append p ![u,v]) ↔
    Function.Injective p ∧ u ∈ (univ \ univ.image p) ∧ v ∈ (univ \ univ.image p).erase u := by
  have two : Function.Injective ![u,v] ↔ v ≠ u := by
    constructor
    · exact fun h => h.ne (show (1 : Fin 2) ≠ 0 by decide)
    · intro h i j e
      fin_cases i <;> fin_cases j
      · rfl
      · exact (h e.symm).elim
      · exact (h e).elim
      · rfl
  simp only [Fin.append_injective_iff,two, Fin.forall_fin_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, mem_erase, mem_sdiff, mem_univ, mem_image, true_and,
    not_exists, ← ne_eq, forall_and]
  tauto

lemma sum_append_distinct {V : Type} [Fintype V] [DecidableEq V] {k : ℕ}
    (f : (Fin (k+2) → V) → ℤ) :
    (∑ a : Fin (k+2) → V with Function.Injective a, f a) =
      ∑ p : Fin k → V with Function.Injective p, ∑ u ∈ (univ \ univ.image p),
        ∑ v ∈ (univ \ univ.image p).erase u, f (Fin.append p ![u,v]) := by
  have split (g : (Fin 2 → V) → ℤ) : ∑ q, g q = ∑ u, ∑ v, g ![u,v] := by
    rw [← sum_two (fun u v => g ![u,v])]
    refine sum_congr rfl fun q _ => congrArg g ?_
    funext i
    fin_cases i <;> rfl
  have full (s : Finset V) (g : V → ℤ) :
      ∑ x ∈ s, g x = ∑ x, if x ∈ s then g x else 0 := by
    rw [← sum_filter]
    simp
  rw [sum_filter, sum_append, sum_filter]
  refine sum_congr rfl fun p _ => ?_
  rw [split, full (univ \ univ.image p)]
  simp only [inj_append_pair, ite_and]
  by_cases hp : Function.Injective p
  · rw [if_pos hp]
    refine sum_congr rfl fun u _ => ?_
    rw [full ((univ \ univ.image p).erase u)]
    by_cases hu : u ∈ (univ \ univ.image p) <;> simp [hp,hu]
  · simp [hp]

end E23Certificate

/- Rooted cuts, density bounds and squares on ordered pairs of distinct outside vertices. -/
namespace E23Certificate
variable {gate : ℤ → Prop}
open scoped Classical BigOperators
open Finset

inductive Rule (gate : ℤ → Prop) where
  | cut (c : Fin 6 → Bool) (f : ℕ → Bool)
  | density (bound : ∀ t, gate t → t = 180)
  | lower (n : ℤ) (bound : ∀ t, gate t → n ≤ t)
  | square (z : ℕ → ℤ)

/-- Count ordered pairs in the root, and scale the other two pieces so that
the average over all 19 ⋅ 18 choices outside the root is the full total. -/
def pairScore (r : Fin 6 → Fin 6 → ℤ) (a : Fin 6 → ℤ) (b : ℤ) : ℤ :=
  (∑ i, ∑ j, r i j) + 38 * (∑ i, a i) + 342 * b

def score (R : Mat 6) (a b : Fin 6 → Bool) (e : Bool) : Rule gate → ℤ
  | .cut c f =>
      pairScore (fun i j => if R i j ∧ c i = c j then 1 else 0)
        (fun i => if a i ∧ c i = f (traceCode a) then 1 else 0)
        (if e ∧ f (traceCode a) = f (traceCode b) then 1 else 0) - 52
  | .density _ =>
      180 - pairScore (fun i j => if R i j then 1 else 0)
        (fun i => if a i then 1 else 0) (if e then 1 else 0)
  | .lower n _ =>
      pairScore (fun i j => if R i j then 1 else 0)
        (fun i => if a i then 1 else 0) (if e then 1 else 0) - n
  | .square z => z (traceCode a)^2 + 18 * z (traceCode a) * z (traceCode b)

variable {V : Type} [DecidableEq V]

lemma outside_const (s : Finset V) (hs : s.card = 19) (z : V → ℤ) :
    (∑ u ∈ s, ∑ _v ∈ s.erase u, z u) = 18 * ∑ u ∈ s, z u := by
  rw [mul_sum]
  refine sum_congr rfl fun u hu => ?_
  simp [card_erase_of_mem hu, hs]

lemma outside_square (s : Finset V) (hs : s.card = 19) (z : V → ℤ) :
    0 ≤ ∑ u ∈ s, ∑ v ∈ s.erase u, (z u ^ 2 + 18 * z u * z v) := by
  have hw : (∑ u ∈ s, ∑ v ∈ s.erase u, (z u ^ 2 + 18 * z u * z v)) =
      18 * (∑ u ∈ s, z u) * (∑ u ∈ s, z u) := by
    rw [show 18 * (∑ u ∈ s, z u) = ∑ u ∈ s, 18 * z u from mul_sum _ _ _, sum_mul]
    refine sum_congr rfl fun u hu => ?_
    rw [sum_add_distrib, sum_const, card_erase_of_mem hu, hs, ← mul_sum,
      ← sum_erase_add s z hu]
    norm_num
    ring
  rw [hw, mul_assoc]
  exact mul_nonneg (by decide) (mul_self_nonneg _)

variable [Fintype V]

lemma pairScore_sum (p : Fin 6 → V) (hp : Function.Injective p)
    (hs : (univ \ univ.image p).card = 19) (w : V → V → ℤ)
    (ws : ∀ u v, w u v = w v u) (wd : ∀ u, w u u = 0) :
    (∑ u ∈ (univ \ univ.image p), ∑ v ∈ (univ \ univ.image p).erase u,
      pairScore (fun i j => w (p i) (p j)) (fun i => w (p i) u) (w u v)) =
    342 * ∑ u, ∑ v, w u v := by
  let s := univ \ univ.image p
  have split (g : V → ℤ) : (∑ u, g u) = (∑ i, g (p i)) + ∑ u ∈ s, g u := by
    rw [← sum_image (f := g) hp.injOn]
    rw [add_comm]
    exact (sum_sdiff (subset_univ (univ.image p))).symm
  have diag (u : V) (hu : u ∈ s) : (∑ v ∈ s.erase u, w u v) = ∑ v ∈ s, w u v :=
    by simpa [wd u] using sum_erase_add s (w u) hu
  have total : (∑ u, ∑ v, w u v) =
      (∑ i, ∑ j, w (p i) (p j)) + 2 * (∑ u ∈ s, ∑ i, w (p i) u) +
        ∑ u ∈ s, ∑ v ∈ s.erase u, w u v := by
    rw [split (fun u => ∑ v, w u v)]
    simp_rw [split (w _)]
    rw [sum_add_distrib, sum_add_distrib, sum_comm (s := univ) (t := s)]
    have cr : (∑ u ∈ s, ∑ i, w u (p i)) = ∑ u ∈ s, ∑ i, w (p i) u :=
      sum_congr rfl fun u _ => sum_congr rfl fun i _ => ws _ _
    rw [cr, sum_congr rfl diag]
    ring
  rw [total]
  simp only [pairScore, sum_add_distrib, ← mul_sum]
  rw [outside_const s hs (fun _ => ∑ i, ∑ j, w (p i) (p j)),
    outside_const s hs (fun u => ∑ i, w (p i) u)]
  rw [sum_const, show s.card = 19 from hs]
  simp only [nsmul_eq_mul, Nat.cast_ofNat]
  ring

lemma score_sum (G : SimpleGraph V) (card : Fintype.card V = 25) (hi : gate (edges G))
    (no : ∀ c, 52 ≤ loss G c) (p : Fin 6 → V) (hp : Function.Injective p) (r : Rule gate) :
    0 ≤ ∑ u ∈ (univ \ univ.image p), ∑ v ∈ (univ \ univ.image p).erase u,
      score (sample G p) (fun i => decide (G.Adj (p i) u))
        (fun i => decide (G.Adj (p i) v)) (decide (G.Adj u v)) r := by
  let s := univ \ univ.image p
  have hs : s.card = 19 := by
    rw [show s = univ \ univ.image p from rfl, card_sdiff_of_subset (subset_univ _),
      card_image_of_injective _ hp, card_univ, card_univ, card, Fintype.card_fin]
  let a (u : V) (i : Fin 6) := decide (G.Adj (p i) u)
  have hc (z : ℤ) : (∑ u ∈ s, ∑ _v ∈ s.erase u, z) = 342 * z := by
    rw [outside_const s hs (fun _ => z), sum_const, hs, nsmul_eq_mul, Nat.cast_ofNat]
    ring
  cases r with
  | square z => exact outside_square s hs (fun u => z (traceCode (a u)))
  | density bd =>
    let w (u v : V) : ℤ := if G.Adj u v then 1 else 0
    have ws (u v : V) : w u v = w v u := by simp only [w, SimpleGraph.adj_comm]
    have wd (u : V) : w u u = 0 := by simp [w]
    simp only [score, sample, decide_eq_true_eq, sum_sub_distrib]
    rw [hc 180, pairScore_sum p hp hs w ws wd, show (∑ u, ∑ v, w u v) = 180 from bd _ hi]
    exact sub_nonneg.mpr le_rfl
  | lower n bd =>
    let w (u v : V) : ℤ := if G.Adj u v then 1 else 0
    have ws (u v : V) : w u v = w v u := by simp only [w, SimpleGraph.adj_comm]
    have wd (u : V) : w u u = 0 := by simp [w]
    simp only [score, sample, decide_eq_true_eq, sum_sub_distrib]
    rw [hc n, pairScore_sum p hp hs w ws wd]
    exact sub_nonneg.mpr (mul_le_mul_of_nonneg_left (bd _ hi) (by decide))
  | cut b f =>
    let c (u : V) := if h : ∃ i, p i = u then b h.choose else f (traceCode (a u))
    have cr (i : Fin 6) : c (p i) = b i := by
      have h : ∃ j, p j = p i := ⟨i,rfl⟩
      simp only [c, dif_pos h, hp h.choose_spec]
    have co (u : V) (hu : u ∈ s) : c u = f (traceCode (a u)) := by
      have h : ¬∃ i, p i = u := by simpa [s] using hu
      exact dif_neg h
    let w (u v : V) : ℤ := if G.Adj u v ∧ c u = c v then 1 else 0
    have ws (u v : V) : w u v = w v u := by
      simp only [w, SimpleGraph.adj_comm, eq_comm]
    have wd (u : V) : w u u = 0 := by simp [w]
    have h : (∑ u ∈ s, ∑ v ∈ s.erase u,
        score (gate := gate) (sample G p) (a u) (a v) (decide (G.Adj u v)) (.cut b f)) =
        ∑ u ∈ s, ∑ v ∈ s.erase u,
          (pairScore (fun i j => w (p i) (p j)) (fun i => w (p i) u) (w u v) - 52) := by
      refine sum_congr rfl fun u hu => sum_congr rfl fun v hv => ?_
      simp only [score, w, cr, co u hu, co v (mem_of_mem_erase hv),
        a, sample, decide_eq_true_eq]
    rw [h]
    simp only [sum_sub_distrib]
    rw [hc 52, pairScore_sum p hp hs w ws wd]
    exact sub_nonneg.mpr (mul_le_mul_of_nonneg_left (no c) (by decide))

end E23Certificate

/- Evaluate the rules directly on the two encoded traces.
The root counts are independent of both traces, and the counts between
the root and the first outside vertex do not depend on the second. -/
namespace E23Certificate
variable {gate : ℤ → Prop}

lemma traceCode_fastBit {n s : ℕ} (hs : s < 2^n) :
    traceCode (fun u : Fin n => fastBit s u) = s := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < n
  · rw [show (traceCode (fun u : Fin n => fastBit s u)).testBit i = fastBit s i from
      traceCode_testBit _ ⟨i,hi⟩,fastBit_eq]
  · have hn := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (le_of_not_gt hi)
    rw [Nat.testBit_eq_false_of_lt ((traceCode_lt _).trans_le hn),
      Nat.testBit_eq_false_of_lt (hs.trans_le hn)]

def sumSix (f : Fin 6 → ℕ) : ℕ :=
  f 0 + (f 1 + (f 2 + (f 3 + (f 4 + f 5))))

lemma sumSix_eq (f : Fin 6 → ℕ) : (sumSix f : ℤ) = ∑ i, (f i : ℤ) := by
  rw [← Nat.cast_sum]
  congr 1

def octRootCut (R : Mat 6) (c : Fin 6 → Bool) : ℕ :=
  sumSix fun i => sumSix fun j => (R i j && (c i == c j)).toNat

def octCrossCut (a : ℕ) (c : Fin 6 → Bool) (d : Bool) : ℕ :=
  sumSix fun i => (fastBit a i && (c i == d)).toNat

def octRootEdges (R : Mat 6) : ℕ := sumSix fun i => sumSix fun j => (R i j).toNat

def octDegree (a : ℕ) : ℕ := sumSix fun i => (fastBit a i).toNat

def quickScore (R : Mat 6) (a b : ℕ) (e : Bool) : Rule gate → ℤ
  | .cut c f =>
      ((octRootCut R c + 38 * octCrossCut a c (f a) +
        342 * (e && (f a == f b)).toNat : ℕ) : ℤ) - 52
  | .density _ =>
      180 - ((octRootEdges R + 38 * octDegree a + 342 * e.toNat : ℕ) : ℤ)
  | .lower n _ =>
      ((octRootEdges R + 38 * octDegree a + 342 * e.toNat : ℕ) : ℤ) - n
  | .square z => z a * (z a + 18 * z b)

def tally (R : Mat 6) (a b : ℕ) (e : Bool) : List (ℕ × Rule gate) → ℤ
  | [] => 0
  | (w,r) :: rs => (w : ℤ) * quickScore R a b e r + tally R a b e rs

lemma quickScore_eq {a b : ℕ} (ha : a < 64) (hb : b < 64)
    (R : Mat 6) (e : Bool) (r : Rule gate) :
    quickScore R a b e r = score R (fun i => fastBit a i) (fun i => fastBit b i) e r := by
  have ht (x : Bool) : (x.toNat : ℤ) = if x then 1 else 0 := by cases x <;> rfl
  have hc (x y z : Bool) : ((x && (y == z)).toNat : ℤ) =
      if x ∧ y = z then 1 else 0 := by cases x <;> cases y <;> cases z <;> rfl
  cases r with
  | cut c f =>
    simp only [quickScore, score, pairScore, octRootCut, octCrossCut,
      traceCode_fastBit (n := 6) ha, traceCode_fastBit (n := 6) hb,
      Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, sumSix_eq, hc]
  | density _ =>
    simp only [quickScore, score, pairScore, octRootEdges, octDegree,
      Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, sumSix_eq, ht]
  | lower _ _ =>
    simp only [quickScore, score, pairScore, octRootEdges, octDegree,
      Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, sumSix_eq, ht]
  | square z =>
    simp only [quickScore, score, traceCode_fastBit (n := 6) ha, traceCode_fastBit (n := 6) hb]
    ring

lemma tally_eq {a b : ℕ} (ha : a < 64) (hb : b < 64) (R : Mat 6) (e : Bool)
    (rules : List (ℕ × Rule gate)) : tally R a b e rules =
    (rules.map (fun q => (q.1 : ℤ) * score R (fun i => fastBit a i)
      (fun i => fastBit b i) e q.2)).sum := by
  induction rules with
  | nil => rfl
  | cons q qs ih =>
    obtain ⟨w,r⟩ := q
    simp only [tally, List.map_cons, List.sum_cons, quickScore_eq ha hb, ih]

end E23Certificate

/- A signed positional encoding of integer coefficients.
The sum of absolute weights bounds the absolute value of every digit. -/

namespace E23Certificate
variable {gate : ℤ → Prop}

def packAdd (a b : ℤ × ℕ) : ℤ × ℕ :=
  (a.1 + b.1, a.2 + b.2)

def pack (bits : ℕ) : List (ℕ × ℤ) → ℤ × ℕ
  | [] => (0,0)
  | (t,w) :: L =>
      let r := pack bits L
      (w * ((2 ^ (bits*t) : ℕ) : ℤ) + r.1, w.natAbs + r.2)

lemma pack_append (bits : ℕ) (L R : List (ℕ × ℤ)) :
    pack bits (L ++ R) = packAdd (pack bits L) (pack bits R) := by
  induction L with
  | nil => simp [pack, packAdd]
  | cons p L ih =>
    obtain ⟨t,w⟩ := p
    simp [pack, packAdd, ih, add_assoc]

def negDigits (b : ℤ) : ℕ → ℤ → Bool
  | 0, _ => true
  | n+1, z => decide (b < 2 * (z % b)) && negDigits b n (z / b + 1)

def packCheck (bits m : ℕ) (z : ℤ × ℕ) : Bool :=
  let b := 2 ^ bits
  decide (2 * z.2 < b) && negDigits (b : ℤ) m z.1

def packZero : List (ℕ × ℤ) → ℤ
  | [] => 0
  | (0,w) :: L => w + packZero L
  | (_+1,_) :: L => packZero L

def packTail : List (ℕ × ℤ) → List (ℕ × ℤ)
  | [] => []
  | (0,_) :: L => packTail L
  | (t+1,w) :: L => (t,w) :: packTail L

lemma pack_split (bits : ℕ) (L : List (ℕ × ℤ)) :
    (pack bits L).1 = packZero L + ((2 ^ bits : ℕ) : ℤ) * (pack bits (packTail L)).1 := by
  induction L with
  | nil => simp [pack, packZero, packTail]
  | cons p L ih =>
    obtain ⟨t,w⟩ := p
    cases t <;> simp only [pack, packZero, packTail, ih, Nat.mul_succ, Nat.mul_zero,
      pow_zero, pow_add, Nat.cast_mul, Nat.cast_one] <;> ring

lemma pack_bounds (bits : ℕ) (L : List (ℕ × ℤ)) :
    (pack bits (packTail L)).2 ≤ (pack bits L).2 ∧
    -((pack bits L).2 : ℤ) ≤ packZero L ∧ packZero L ≤ ((pack bits L).2 : ℤ) := by
  induction L with
  | nil => simp [pack, packZero, packTail]
  | cons p L ih =>
    obtain ⟨t,w⟩ := p
    cases t <;> simp only [pack, packZero, packTail] <;> omega

lemma pack_eval (L : List (ℕ × ℤ)) (F : ℕ → ℤ) :
    (L.map (fun p => p.2 * F p.1)).sum =
      packZero L * F 0 + ((packTail L).map (fun p => p.2 * F (p.1+1))).sum := by
  induction L with
  | nil => simp [packZero, packTail]
  | cons p L ih =>
    obtain ⟨t,w⟩ := p
    cases t <;> simp only [List.map_cons, List.sum_cons, packZero, packTail, ih] <;> ring

lemma negDigits_step {bits n : ℕ} {L : List (ℕ × ℤ)}
    (check : packCheck bits (n+1) (pack bits L) = true) :
    packZero L < 0 ∧ packCheck bits n (pack bits (packTail L)) = true := by
  simp only [packCheck, negDigits, Bool.and_eq_true_iff, decide_eq_true_eq] at check ⊢
  obtain ⟨small, sign, rest⟩ := check
  obtain ⟨tail, lo, hi⟩ := pack_bounds bits L
  rw [pack_split, Int.add_mul_emod_self_left] at sign
  have neg : packZero L < 0 := by
    by_contra! h
    rw [Int.emod_eq_of_lt h (by omega)] at sign
    omega
  rw [pack_split, Int.add_mul_ediv_left _ _ (by omega),
    Int.ediv_eq_neg_one_of_neg_of_le neg (by omega),
    show (-1 : ℤ) + (pack bits (packTail L)).1 + 1 = (pack bits (packTail L)).1 by omega] at rest
  exact ⟨neg, by omega, rest⟩

lemma pack_nonpos {bits m : ℕ} {L : List (ℕ × ℤ)}
    (check : packCheck bits m (pack bits L) = true)
    (F : ℕ → ℤ) (nn : ∀ i, i < m → 0 ≤ F i) (stop : ∀ i, m ≤ i → F i = 0) :
    (L.map (fun p => p.2 * F p.1)).sum ≤ 0 ∧
    ∀ i, 0 < F i → (L.map (fun p => p.2 * F p.1)).sum < 0 := by
  induction m generalizing L F with
  | zero =>
    have zero (i) := stop i (Nat.zero_le _)
    simp [zero]
  | succ n ih =>
    obtain ⟨neg, rest⟩ := negDigits_step check
    obtain ⟨le, lt⟩ := ih rest (fun i => F (i+1))
      (fun i hi => nn _ (by omega)) (fun i hi => stop _ (by omega))
    rw [pack_eval]
    have first := mul_nonpos_of_nonpos_of_nonneg neg.le (nn 0 (by omega))
    refine ⟨add_nonpos first le, ?_⟩
    rintro (_|i) pos
    · exact add_neg_of_neg_of_nonpos (mul_neg_of_neg_of_pos neg pos) le
    · exact add_neg_of_nonpos_of_neg first (lt i pos)

lemma pack_negative {bits m : ℕ} {L : List (ℕ × ℤ)}
    (check : packCheck bits m (pack bits L) = true)
    (F : ℕ → ℤ) (nn : ∀ i, i < m → 0 ≤ F i) (stop : ∀ i, m ≤ i → F i = 0)
    (pos : ∃ i, 0 < F i) : (L.map (fun p => p.2 * F p.1)).sum < 0 := by
  obtain ⟨i,hi⟩ := pos
  exact (pack_nonpos check F nn stop).2 i hi

end E23Certificate

/- Labeled induced copies on distinct vertices. -/

namespace E23Certificate
variable {gate : ℤ → Prop}
open scoped Classical BigOperators
open Finset

noncomputable def copies {V : Type} [Fintype V] (G : SimpleGraph V) {n : ℕ} (R : Mat n) : ℤ :=
  ((univ.filter (fun a : Fin n → V => Function.Injective a ∧ sample G a = R)).card : ℤ)

lemma copies_reindex {V : Type} [Fintype V] (G : SimpleGraph V) {n : ℕ} {A B : Mat n}
    (h : Reindex A B) : copies G A = copies G B := by
  obtain ⟨σ,rfl⟩ := h
  unfold copies
  apply congrArg Nat.cast
  apply card_bij' (fun a _ => a ∘ σ) (fun a _ => a ∘ σ.symm)
  · intro a ha
    obtain ⟨hi,hs⟩ := (mem_filter.mp ha).2
    exact mem_filter.mpr ⟨mem_univ _, hi.comp σ.injective, congrArg (fun M => on M σ) hs⟩
  · intro a ha
    obtain ⟨hi,hs⟩ := (mem_filter.mp ha).2
    refine mem_filter.mpr ⟨mem_univ _, hi.comp σ.symm.injective, ?_⟩
    change on (sample G a) σ.symm = A
    rw [hs]
    funext i j
    simp [on]
  · exact fun a _ => funext fun i => congrArg a (σ.apply_symm_apply i)
  · exact fun a _ => funext fun i => congrArg a (σ.symm_apply_apply i)

lemma copies_bad {V : Type} [Fintype V] (G : SimpleGraph V) (tri : G.CliqueFree 3)
    {n : ℕ} {A : Mat n} (h : ¬ Good A) : copies G A = 0 := by
  unfold copies
  simp only [Nat.cast_eq_zero, card_eq_zero, filter_eq_empty_iff]
  intro a _ ha
  exact h (ha.2 ▸ good_sample tri a)

def pattern (R : Mat 6) (a b : ℕ) (e : Bool) : Mat 8 :=
  newVertex (newVertex R (fun i => fastBit a i)) (Fin.lastCases e (fun i => fastBit b i))

end E23Certificate

/- Average a rooted inequality over all distinct labeled copies of each extension. -/

namespace E23Certificate
variable {gate : ℤ → Prop}
open scoped Classical BigOperators
open Finset

lemma sum_copies_mul {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) {n : ℕ} (T : Mat n) (w : ℤ) :
    w * copies G T = ∑ a : Fin n → V with Function.Injective a,
      if sample G a = T then w else 0 := by
  rw [← sum_filter, filter_filter, sum_const, nsmul_eq_mul, mul_comm]
  unfold copies
  congr 3
  ext a
  simp

lemma sixBits {a b : ℕ} (ha : a < 64) (hb : b < 64)
    (h : ∀ i : Fin 6, fastBit a i = fastBit b i) : a = b := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < 6
  · simpa only [fastBit_eq] using h ⟨i,hi⟩
  have pow : 64 ≤ 2^i := Nat.pow_le_pow_right (by decide : 0 < 2) (show 6 ≤ i by omega)
  rw [Nat.testBit_lt_two_pow (ha.trans_le pow), Nat.testBit_lt_two_pow (hb.trans_le pow)]

lemma pattern_injective {R S : Mat 6} {a b c d : ℕ} {e f : Bool}
    (ha : a < 64) (hb : b < 64) (hc : c < 64) (hd : d < 64)
    (h : pattern R a b e = pattern S c d f) :
    R = S ∧ a = c ∧ b = d ∧ e = f := by
  have get (i j) := congrFun (congrFun h i) j
  refine ⟨?_, sixBits ha hc ?_, sixBits hb hd ?_, ?_⟩
  · funext i j
    simpa only [pattern, newVertex_org_org, newVertex_org_last, Fin.lastCases_castSucc, Fin.lastCases_last] using get i.castSucc.castSucc j.castSucc.castSucc
  · intro i
    simpa only [pattern, newVertex_org_org, newVertex_org_last, Fin.lastCases_castSucc, Fin.lastCases_last] using get i.castSucc.castSucc (Fin.last 6).castSucc
  · intro i
    simpa only [pattern, newVertex_org_org, newVertex_org_last, Fin.lastCases_castSucc, Fin.lastCases_last] using get i.castSucc.castSucc (Fin.last 7)
  · simpa only [pattern, newVertex_org_org, newVertex_org_last, Fin.lastCases_castSucc, Fin.lastCases_last] using get (Fin.last 6).castSucc (Fin.last 7)

lemma sample_snoc {V : Type} (G : SimpleGraph V) {n : ℕ} (p : Fin n → V) (u : V) :
    sample G (Fin.snoc p u : Fin (n+1) → V) =
      newVertex (sample G p) (fun i => decide (G.Adj (p i) u)) := by
  funext i j
  induction i using Fin.lastCases <;> induction j using Fin.lastCases <;>
    simp [sample, SimpleGraph.adj_comm]

lemma sample_pattern {V : Type} (G : SimpleGraph V) (p : Fin 6 → V) (u v : V) :
    sample G (Fin.append p ![u,v]) =
      pattern (sample G p) (traceCode (fun i => decide (G.Adj (p i) u)))
        (traceCode (fun i => decide (G.Adj (p i) v))) (decide (G.Adj u v)) := by
  have pair : ![u,v] = (Fin.snoc (Fin.cons u Fin.elim0) v : Fin 2 → V) := by
    funext i
    fin_cases i <;> rfl
  rw [pair, Fin.append_snoc, ← Fin.snoc_eq_append, sample_snoc, sample_snoc]
  unfold pattern
  simp only [fastBit_eq, traceCode_testBit]
  congr 1
  funext i
  induction i using Fin.lastCases <;> simp only [Fin.snoc_last, Fin.snoc_castSucc, Fin.lastCases_last, Fin.lastCases_castSucc]

lemma sum_pattern_score (R S : Mat 6) (c d : ℕ) (f : Bool) (hc : c < 64) (hd : d < 64)
    (r : Rule gate) :
    (∑ a ∈ range 64, ∑ b ∈ range 64, ∑ e : Bool,
      if pattern S c d f = pattern R a b e then
        score R (fun i => fastBit a i) (fun i => fastBit b i) e r else 0) =
      if S = R then score S (fun i => fastBit c i) (fun i => fastBit d i) f r else 0 := by
  rw [sum_eq_single_of_mem c (mem_range.mpr hc)]
  · rw [sum_eq_single_of_mem d (mem_range.mpr hd)]
    · rw [sum_eq_single_of_mem f (mem_univ f)]
      · by_cases eq : S = R
        · subst S; simp
        · rw [if_neg eq, if_neg (fun h => eq (pattern_injective hc hd hc hd h).1)]
      · intro e _ ne
        exact if_neg (fun h => ne (pattern_injective hc hd hc hd h).2.2.2.symm)
    · intro b hb ne
      refine sum_eq_zero fun e _ => if_neg ?_
      exact fun h => ne (pattern_injective hc hd hc (mem_range.mp hb) h).2.2.1.symm
  · intro a ha ne
    refine sum_eq_zero fun b hb => sum_eq_zero fun e _ => if_neg ?_
    exact fun h => ne (pattern_injective hc hd (mem_range.mp ha) (mem_range.mp hb) h).2.1.symm

lemma sum_extensions {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (card : Fintype.card V = 25) (hi : gate (edges G)) (no : ∀ c, 52 ≤ loss G c)
    (R : Mat 6) (r : Rule gate) :
    0 ≤ ∑ a ∈ Finset.range 64, ∑ b ∈ Finset.range 64, ∑ e : Bool,
      score R (fun i => fastBit a i) (fun i => fastBit b i) e r * copies G (pattern R a b e) := by
  simp_rw [sum_copies_mul, sum_comm (s := (univ : Finset Bool)) (t := (univ : Finset (Fin 8 → V)).filter Function.Injective),
    sum_comm (s := range 64) (t := (univ : Finset (Fin 8 → V)).filter Function.Injective)]
  rw [sum_append_distinct (k := 6)]
  refine sum_nonneg fun p hp => ?_
  have reduce (u v : V) :
      (∑ a ∈ range 64, ∑ b ∈ range 64, ∑ e : Bool,
        if sample G (Fin.append p ![u,v]) = pattern R a b e then
          score R (fun i => fastBit a i) (fun i => fastBit b i) e r else 0) =
      if sample G p = R then score (sample G p) (fun i => decide (G.Adj (p i) u))
          (fun i => decide (G.Adj (p i) v)) (decide (G.Adj u v)) r else 0 := by
    rw [sample_pattern, sum_pattern_score _ _ _ _ _ (traceCode_lt _) (traceCode_lt _)]
    simp only [fastBit_eq, traceCode_testBit]
  simp_rw [reduce]
  by_cases eq : sample G p = R
  · simp only [if_pos eq]
    exact score_sum G card hi no p (mem_filter.mp hp).2 r
  · simp [eq]

end E23Certificate

/- Nonvanishing of the copy counts and conversion to an undirected cut. -/

namespace E23Certificate
variable {gate : ℤ → Prop}
open scoped Classical
open Finset SimpleGraph

lemma copies_of_sample {V : Type} [Fintype V] (G : SimpleGraph V)
    {n : ℕ} (a : Fin n → V) (ha : Function.Injective a) : 0 < copies G (sample G a) := by
  rw [copies, Nat.cast_pos, card_pos]
  exact ⟨a, mem_filter.mpr ⟨mem_univ _,ha,rfl⟩⟩

/-- The first eight vertices give a positive count for some representative. -/
lemma copies_pos (G : SimpleGraph (Fin 25)) (tri : G.CliqueFree 3) (ar : Array ℕ)
    (cover : ∀ A : Mat 8, Good A → ∃ i : Fin ar.size, Reindex A (colex 8 ar[i])) :
    ∃ i : Fin ar.size, 0 < copies G (colex 8 ar[i]) := by
  let a : Fin 8 → Fin 25 := Fin.castLE (by decide)
  have ha : Function.Injective a := fun _ _ h => Fin.ext (congrArg (fun x : Fin 25 => x.val) h)
  obtain ⟨i,hi⟩ := cover _ (good_sample tri a)
  refine ⟨i, ?_⟩
  rw [← copies_reindex G hi]
  exact copies_of_sample G a ha

/-- Each undirected edge contributes twice to the ordered count. -/
lemma ordered_edges (G : SimpleGraph (Fin 25)) [DecidableRel G.Adj] :
    edges G = 2 * (G.edgeFinset.card : ℤ) := by
  have count : (∑ i, ∑ j, if G.Adj i j then (1:ℕ) else 0) = 2 * G.edgeFinset.card := by
    rw [← G.sum_degrees_eq_twice_card_edges]
    apply sum_congr rfl
    intro i _
    simp [← G.card_neighborFinset_eq_degree, G.neighborFinset_eq_filter, sum_boole]
  have h := congrArg (fun n : ℕ => (n : ℤ)) count
  simp only [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero] at h
  refine Eq.trans ?_ h
  unfold edges
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  by_cases e : G.Adj i j <;> simp [e]

lemma loss_double (G : SimpleGraph (Fin 25)) (c : Fin 25 → Bool) :
    ∃ k : ℕ, loss G c = 2 * k := by
  let M : SimpleGraph (Fin 25) := {
    Adj := fun i j => G.Adj i j ∧ c i = c j
    symm := ⟨fun _ _ e => ⟨e.1.symm, e.2.symm⟩⟩
    loopless := ⟨fun i e => G.loopless.irrefl i e.1⟩ }
  refine ⟨M.edgeFinset.card, ?_⟩
  have cost : loss G c = edges M := by
    unfold loss edges
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    by_cases e : M.Adj i j
    · exact (if_pos (show G.Adj i j ∧ c i = c j from e)).trans (if_pos e).symm
    · exact (if_neg (show ¬(G.Adj i j ∧ c i = c j) from e)).trans (if_neg e).symm
  rw [cost, ordered_edges]

def Solves (gate : ℤ → Prop) : Prop :=
  ∀ G : SimpleGraph (Fin 25), G.CliqueFree 3 → gate (edges G) → (∀ c, 52 ≤ loss G c) → False

lemma eq90_cut (a : Solves (fun m => m = 180))
    (G : SimpleGraph (Fin 25)) (tf : G.CliqueFree 3) (heq : edges G = 180) :
    ∃ c, loss G c ≤ 50 := by
  by_contra! no
  have h (c : Fin 25 → Bool) : 52 ≤ loss G c := by
    obtain ⟨k, hk⟩ := loss_double G c
    have := no c
    omega
  exact a G tf heq h

end E23Certificate

/- Verified single-vertex extensions through eight positions. -/
open scoped BigOperators Classical
open Finset
namespace E23Certificate
variable {gate : ℤ → Prop}

/-- A valid witness packs the permutation and target class. Invalid traces
    instead store the two endpoints of an edge inside the trace. -/
def valid (j : ℕ) : Bool := decide (256 ≤ j)

def octPos (u v : ℕ) : ℕ := v * (v-1) / 2 + u

def octIndex (u v : ℕ) : ℕ :=
  if u < v then octPos u v else octPos v u

def octImage (n j u : ℕ) : ℕ := (j / 2^(4*u) % 16) % (n+1)

def octPairs (n a b j : ℕ) : Bool :=
  scan (fun v =>
    let y := octImage n j v
    scan (fun u =>
      let x := octImage n j u
      (x != y) && (fastBit a (octIndex x y) == fastBit b (octPos u v))) 0 v)
  0 (n+1)

def octIndependent (n a s : ℕ) : Bool :=
  scan (fun v => !fastBit s v ||
    scan (fun u => !(fastBit s u && fastBit a (octPos u v))) 0 v) 0 n

def octBad (n a s j : ℕ) : Bool :=
  let u := j%16
  let v := j/16
  (u < v) && (v < n) && fastBit s u && fastBit s v && fastBit a (octPos u v)

def octChecked (n : ℕ) (ar arr js : Array ℕ) (i s : ℕ) : Bool :=
  let a := ar[i]!
  let j := jumpAt (n+1) js i s
  if valid j then
    let t := targetAt (n+1) j
    octIndependent n a s && (t < arr.size) && octPairs n (appendCode n a s) arr[t]! j
  else octBad n a s j

lemma oct_pos {u v : ℕ} (h : u < v) : pos u v = octPos u v := by
  simp [pos, min_eq_left h.le, max_eq_right h.le, tri, Nat.choose_two_right, octPos]

lemma oct_index (u v : ℕ) : octIndex u v = pos u v := by
  unfold octIndex
  split
  · exact (oct_pos ‹_›).symm
  · have h : v ≤ u := by omega
    simp [pos,min_eq_right h,max_eq_left h,tri,Nat.choose_two_right,octPos]

lemma oct_in {n a s : ℕ} (h : octIndependent n a s = true) :
    independenceTest (colex n a) (fun u => fastBit s u) = true := by
  simp only [octIndependent,scan,List.all_eq_true,List.mem_range,zero_add,Bool.or_eq_true,
    Bool.not_eq_true',Bool.and_eq_false_iff] at h
  have aux (u v : Fin n) (hu : fastBit s u = true) (hv : fastBit s v = true)
      (hlt : u < v) : colex n a u v = false := by
    have hh := h v v.isLt
    simp only [hv, Bool.true_eq_false, false_or] at hh
    have he := hh u hlt
    simp [hu] at he
    simpa [colex,ne_of_lt hlt,oct_pos (show u.val < v.val from hlt)] using he
  simp only [independenceTest,List.all_eq_true,List.mem_finRange,forall_const]
  intro u v
  by_cases hu : fastBit s u = true
  · by_cases hv : fastBit s v = true
    · rcases lt_trichotomy u v with hlt | hlt | hlt
      · simp [aux u v hu hv hlt]
      · subst v; simp [colex]
      · have sym : colex n a u v = colex n a v u := by
          simp [colex,pos,min_comm,max_comm,eq_comm]
        simp [sym,aux v u hv hu hlt]
    · simp [hv]
  · simp [hu]

lemma oct_out {n a s j : ℕ} (h : octBad n a s j = true) :
    independenceTest (colex n a) (fun u => fastBit s u) ≠ true := by
  simp only [octBad,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨lt,lt'⟩,hu⟩,hv⟩,he⟩ := h
  intro hi
  simp only [independenceTest,List.all_eq_true,List.mem_finRange,forall_const] at hi
  let u : Fin n := ⟨j%16, lt_trans lt lt'⟩
  let v : Fin n := ⟨j/16, lt'⟩
  have ne : u ≠ v := ne_of_lt (show u < v from lt)
  have hc : colex n a u v = true := by
    simp only [colex, ne, if_false, u, v, oct_pos lt, he]
  have hu' : fastBit s u = true := hu
  have hv' : fastBit s v = true := hv
  simpa [hu',hv',hc] using hi u v

lemma oct_pairs {n a b j : ℕ} (h : octPairs n a b j = true) :
    injTest (imageAt (n := n+1) j) = true ∧ checkUpper (n+1) a b (imageAt j) = true := by
  simp only [octPairs,scan,List.all_eq_true,List.mem_range,zero_add,
    Bool.and_eq_true,bne_iff_ne,beq_iff_eq] at h
  let f := imageAt (n := n+1) j
  have aux (u v : Fin (n+1)) (h' : u < v) :
      f u ≠ f v ∧ colex (n+1) a (f u) (f v) = colex (n+1) b u v := by
    obtain ⟨hne,he⟩ := h v v.isLt u h'
    have hne' : f u ≠ f v := fun eq => hne (congrArg Fin.val eq)
    rw [oct_index] at he
    refine ⟨hne', ?_⟩
    simp only [colex,hne',ne_of_lt h',if_false,oct_pos (show u.val < v.val from h')]
    exact he
  constructor
  · simp only [injTest,List.all_eq_true,List.mem_finRange,forall_const,
      Bool.or_eq_true,bne_iff_ne,beq_iff_eq]
    intro u v
    rcases lt_trichotomy u v with h' | h' | h'
    · exact .inl (aux u v h').1
    · exact .inr h'
    · exact .inl (aux v u h').1.symm
  · simp only [checkUpper,List.all_eq_true,List.mem_finRange,forall_const]
    intro u v
    split
    · exact beq_iff_eq.mpr (aux u v ‹_›).2
    · rfl

lemma jump_ok {n : ℕ} {ar arr js : Array ℕ}
    (ch : scan (fun i => scan (octChecked n ar arr js i) 0 (2^n)) 0 ar.size = true)
    (i : Fin ar.size) {s : ℕ} (hs : s < 2^n) :
    let j := jumpAt (n+1) js i.val s
    (valid j = true ↔ independenceTest (colex n ar[i]) (fun u => fastBit s u) = true) ∧
    (valid j = true → (targetAt (n+1) j < arr.size ∧
      injTest (imageAt (n := n+1) j) = true ∧
      checkUpper (n+1) (appendCode n ar[i] s) arr[targetAt (n+1) j]! (imageAt j) = true)) := by
  simp only [scan,List.all_eq_true,List.mem_range,zero_add] at ch
  have hc := ch i i.isLt s hs
  simp only [octChecked,getElem!_pos ar i.val i.isLt] at hc
  dsimp only
  split at hc
  next hv =>
    simp only [Bool.and_eq_true,decide_eq_true_eq] at hc
    exact ⟨iff_of_true hv (oct_in hc.1.1), fun _ => ⟨hc.1.2,oct_pairs hc.2⟩⟩
  next hv => exact ⟨iff_of_false hv (oct_out hc),fun h => False.elim (hv h)⟩

lemma oct_cover_step {n : ℕ} (ar arr js : Array ℕ)
    (hr : ∀ i : Fin ar.size, ar[i] < 2^(tri n))
    (old : ∀ A : Mat n, Good A → ∃ i : Fin ar.size, Reindex A (colex n ar[i]))
    (ch : scan (fun i => scan (octChecked n ar arr js i) 0 (2^n)) 0 ar.size = true) :
    ∀ A : Mat (n+1), Good A → ∃ i : Fin arr.size, Reindex A (colex (n+1) arr[i]) := by
  apply colex_cover_step ar arr js hr old
  simp only [scan,List.all_eq_true,List.mem_range,zero_add]
  intro i hi s hs
  have ok := jump_ok ch ⟨i,hi⟩ hs
  simp only [fastChecked,dif_pos hi]
  split
  next ht =>
    have hh := ok.2 (ok.1.mpr ht)
    exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨decide_eq_true hh.1, hh.2.1⟩, hh.2.2⟩
  next => rfl

def cr7 : Array ℕ := #[
  0, 1048576, 1572864, 1835008, 1966080, 2031616, 2064384, 1556480, 1327104, 278528, 507904, 409600, 475136, 1458176, 1523712,
  1040384, 946176, 1011712, 651264, 1269760, 1007616, 1302528, 942080, 679936, 778240, 1044480, 811008, 253952, 913408, 880640,
  745472, 221184, 482816, 777728, 515584, 417280, 679424, 1013760, 727552, 1088000, 203264, 39424, 694784, 170496, 662016,
  1047552, 1612288, 236032, 155136, 744960, 1046528, 137728, 253440, 980992, 563712, 760320, 506624, 472960, 441088, 743936,
  1223424, 436992, 112512, 469760, 479744, 70144, 1135104, 305920, 414208, 240384, 374656, 1397248, 728576, 473856, 1159936,
  111360, 113408, 174848, 481792, 637696, 1684224, 207616, 375552, 237056, 505728, 711168, 663040, 502528, 449024, 507840,
  208608, 247456, 241376, 506752, 310144, 174304, 1083616, 473984, 507648, 218784, 120480, 507776, 382624, 511744, 503552,
  495360, 1345760
]

def cj7 : Array ℕ := #[
  0xcca8642015950c8402b2a19008465432100aca8620411950c480232a18108365432100aca842061195084c0232a101883654231008ca820640d9504c801b2a01908265432100aca642081194c85002329902083653241008ca620840d94c50801b29821082653421008ca420860d94850c01b29021882652431006ca20864099450c80132821908165432100ac86420a1190c85402321902883643251008c8620a40d90c54801b21829082643521008c8420a60d90854c01b21029882642531006c820a64099054c801320299081645321008c6420a80d8c855001b1902a082632541006c620a84098c5508013182a1081635421006c420a860988550c013102a1881625431004c20a864058550c800b02a190806543210bfbebdbcbbbab9b8b7b6b5b4b3b2b1b0afaeadacabaaa9a8a7a6a5a4a3a2a1a09f9e9d9c9b9a999897969594939291908f8e8d8c8b8a89888786858483828180,
  0xeca8642039950c840732a19008d65432101cca8620435950c4806b2a18108865432101cca842063595084c06b2a10188865423101aca82064219504c80432a01908256432100ec8a642039914c840732299008d64532101cc8a620435914c4806b2298108864532101cc8a42063591484c06b2290188864523101ac8a2064219144c804322819082465321014ca8642031950c840632a19008b654321018ca862042d950c4805b2a181089654321018ca842062d95084c05b2a101889654231016ca82064259504c804b2a019081546321054545454545454545454545454545454afaeadacabaaa9a8a7a6a5a4a3a2a1a09f9e9d9c9b9a999897969594939291908f8e8d8c8b8a89888786858483828180,
  0x2aca864204d950c8409b2a19008d562431026ca86204355850c806ab021908356432101eca8642051950c840a32a190096654321028ca8620459950c480b32a18109a654321030ca8642079950c840f32a19009765432103cca862045d950c480bb2a181088546321030ca684207994d0840f329a1009765342103cca682045d94d0480bb29a01088536421036ca864207d950c840fb2a19008b56243103eca862042d5850c805ab02190825436210535353535353535354545454545454545353535353535353a7a6a5a4a3a2a1a09f9e9d9c9b9a999897969594939291908f8e8d8c8b8a89888786858483828180,
  0x2aac20864395850c8072b0219084564321032ca8642045950c8408b2a190090654321038ca8642075950c840eb2a190096564321038ca84620759508c40eb2a118096564231024ca86420795904c80f2b201908d546321038ca648207594c9040eb29920096563241024ca684207958c5080f2b182108d536421024ca486207958850c0f2b102188d526431036ac20864315850c8062b0219083543261052525252535353535252525254545454525252525353535352525252a3a2a1a09f9e9d9c9b9a999897969594939291908f8e8d8c8b8a89888786858483828180,
  0x3ab0219085564321064ca8642095950c841ab2a19081156432106aca8624045590c480e2b218109456432106aca842604559084c0e2b2101894564231038ac82064515904c80c2b201908e54632106aca642804558c8500e2b1902094563241038ac620845158c5080c2b182108e536421038ac420865158850c0c2b102188e526431030ac20864394590c8052b02190845432160515152525151535351515252515154545151525251515353515152525151a1a09f9e9d9c9b9a999897969594939291908f8e8d8c8b8a89888786858483828180,
  0x656432105aca86420c9590c84192b2190099564321064ac8620465590c480cab218108f564321064ac842066559084c0cab210188f564231032ac820643d5904c807ab2019087546321064ac642086558c8500cab190208f563241032ac620843d58c50807ab1821087536421032ac420863d58850c07ab102188752643101eac208641d4590c803a83219085543210650515052505150535051505250515054505150525051505350515052505150a09f9e9d9c9b9a999897969594939291908f8e8d8c8b8a89888786858483828180,
  0x1732a19081e54632105cca68420794d908413b2a19080c54362106eca8642099950c841532a19082c654321054ca86240b1950c481b32a19081f54632106eca684209994d08415329a1082c653421054ca68240b194d0481b329a1081f53642105eca86420a1950c8415b2a190833654321056ca86240cd950c4814b2a19080b543216043434343434343435151525251519d9c5151525251519b9a5151525251519998434343434343434397969594939291908f8e8d8c8b8a89888786858483828180,
  0x7a9b210807543621042ca86420c5950c8418b2a1900a4654321062ca8620491950c481232a181095546321044ca8642081950c841032a1900a3654321040ca862048d950c4811b2a181098534621068ca86420dd590c841bab21900b065432106eac86204c1950c481832a18108e54321064343434343434343505150525051505450515052505150995051505250515098434343434343434397969594939291908f8e8d8c8b8a89888786858483828180,
  0x61518c840c29b21080a543621068ac8642121950c842432a1900d6654321090ca8620559950c482b32a18109b546321068ac684212194d08424329a100d6653421090ca682055994d0482b329a0109b5364210a6ca86420bd590c8417ab21900a725431065eac862049c550c819382a190b0c54321064343434343434343505150525051509a50515052505150995051505250515098434343434343434397969594939291908f8e8d8c8b8a89888786858483828180,
  0x488ca46211d950c8423b2a19009653642105cac8620509950c842132a19008d543621048ac864211d9148c423b2291809642653105c8ca4207099148c42132291808d452631046ac6842101950c842032a1900c46543210ac8ca4620b11948c4162329180975346210acac86420b1590c84162b219009742563106cac86204ccd58508199ab021088543261043434343434343435252525254545454525252529f9e9d9c525252529b9a9998434343434343434397969594939291908f8e8d8c8b8a89888786858483828180,
  0x486ac0842514d9084181ab02108e543621062ac86420ed950c842ab2a1908475462310aaca862411d5184c81722b010993546321040ac6842139950c842c32a1908405634210b0ca862410158d0482b1ab02109e534621090ac8642099590c84152b21900c2452613054ac862050914588c13a2b01098d5432160434343434343434351515252515154545151525251519b9a5151525251519998434343434343434397969594939291908f8e8d8c8b8a89888786858483828180,
  0x606ca482109590c48212b21810975463210608ca46210958d048212b1a0109753642104eac86204cc990d44199321a808b543621060ac864210918944c2123128189742653104e8ca4206ccd94904199b292008b452631060ac6842108d89450211b128209732654104e6ca4208cd1948c419a3291808b35264104e4c8620acd590c8419ab219008b243651052ac8620505950c8420b2a1900895432610434343434343434352525252a3a2a1a0525252529f9e9d9c525252529b9a9998434343434343434397969594939291908f8e8d8c8b8a89888786858483828180,
  0xa0ca86420ed5184c81daa3019090546321094ca86420995184c8132a3019096543261094c8a6420991584c81322b0190964532610a0c64a820ecc985501d99302a090326541094c64a82098c985501319302a096325461094c46a820988d85501311b02a096235461096ca86420a15184c8142a301909a54326104242424243434343424242429b9a999852525252535353535252525297969594424242424343434342424242939291908f8e8d8c8b8a89888786858483828180,
  0x2aaa301909d546321078ca86421015098c4152a301909e543261078c8a6241011458c81522b01891e4531620aeca86420fd950c841eb2a19082632516407ac8a624098c5099421b2a19084253426108aca8642145950c8426b2a19082c45263109ac8a6240b15058c815aa301909754321604242424243434343424242425151999851515353515153535151979651519594424242424343434342424242939291908f8e8d8c8b8a89888786858483828180,
  0x628ac064245518c841baa301909454326109eca86421395184c82422b01909d543261070ca8642125950c841d32a19083b3251640a4ca86420fd590c841eab21900c75342610a4ca84620fd5908c41eab21180c7524361098ca86420995058c817aa301909654321604242424243434343424242425151979651515252515153535151525251519594424242424343434342424242939291908f8e8d8c8b8a89888786858483828180,
  0x355463210408ac26407150c858102a301909c4532061a8ca86420e5950c841cb229900ba54632108cca8642149518c482922b1810d554362108cca846214951884c2922b1018d554263107cca86421211458c8242a031909d54321064141424241414343414142424141509450525052505350535052505250935092414142424141434341414242414191908f8e8d8c8b8a89888786858483828180,
  0x10aa30190a55463210688ac06424550c8581a2a30190914532160baca8642185950c841cab2190849546321072ac8624125518c482f32a19083b543621072ac842612551884c2f32a11883b5426310bcca82640ed5058c829aa301909054321604141424241414343414142424141959451515252515153535151525251519392414142424141434341414242414191908f8e8d8c8b8a89888786858483828180,
  0xa0ac8642090d509841212a1b08155432610a08ca20649051418c920228b19154510632ceca864213d590c8427ab21900ca54632109e8ca2064f1518c481e2a31810ae45361029e8ca2046f151884c1e2a31018ae4526103948ac2064b95058c8172a031909354321064242424243434343424242425051505450515097505150965051509550515094424242424343434342424242939291908f8e8d8c8b8a89888786858483828180,
  0x12546321094ac8642158d509842b12a1b081b5432610948ca20655851418cab0228b191b4510632d2ca8642131590c84262b21900cb5643210988ca206535518c4826aa31810b64536102988ca20473551884c26aa31018b64526103968ca2064d95058c81b2a031909f54321064242424243434343424242425051509850515097505150965051509550515094424242424343434342424242939291908f8e8d8c8b8a89888786858483828180,
  0x71518c8411a2b11881854326109e8ac2065615184c82c2a30190925436210d0ca8642149590c84292b21900ca5326410bc8ca6204f5518c481eaa31810ae35421067c8ca2065155908c422ab21180d64526310988ac2064a95058c8152a031909e54321064242424243434343424242425051509650515053505150535051509550515094424242424343434342424242939291908f8e8d8c8b8a89888786858483828180,
  0xcaa319080f5432610ceac86420811458c81022831909c5432610c4ca86420e1590c841c2b21900d05326410d0ac864215d590c842bab21900a44536210d0ac846215d5908c42bab21180a44526310d2ac86420dd5058c81baa031909454321064242424243434343424242425051509550515052505150535051505250515094424242424343434342424242939291908f8e8d8c8b8a89888786858483828180,
  0x64a8c64206550c858112a30190b55432160caca8642175590c842a2b21908385463210a8ac86240e1518c48342a31810b14536210a8ac84260e151884c342a31018b14526310d0a8c2064c51458c81a22831909154321064141424241414343414142424141509350515052505150535051505250515092414142424141434341414242414191908f8e8d8c8b8a89888786858483828180,
  0xb5518c84192a19083324532106b2ca8642195518c8432aa31900e25463210caa8c620589518c48312a31810a15436210caa8c42078951884c312a31018a15426310c4a8c2064855058c810aa03190a554321064041404240414043404140424041409250515052505150535051505250515091404140424041404340414042404140908f8e8d8c8b8a89888786858483828180,
  0x312a13188215432610d0a846c20c514c841b42291b08315432106ba620ca84e0c415189c180aa31503541062b8ca8642169950c842d32a1900de254310672260a8c4e8c415189d180aa313b54321063232323240414043404140914041409032323232505150535051508f5051508e32323232404140434041408d4041408c323232328b8a89888786858483828180,
  0x70a62c840c4d505882ba98a31024354126070840ca62c491418c6ba102b18a42450361ccca86421494c518831b229180d55341260ccc8a46038d950c84292102b18d54250361c8ca86420f544d0981ea0129b0c754321063232323241414343414150524141505432323232509350925052505250915090323232324141434341418f8e41418d8c323232328b8a89888786858483828180,
  0x7a86ac240f509584c17a2993086a65432109a86ac241a99508c426a12b098606543210568a642c0a90c558815210ab182714326057a260c84aa84d01896698823293643156207a240c86aa849018d669082329b642156305e2064c8a9d04c994158819232b35432106323232324041409740414096404140953232323251519493515192915151908f323232324041408e4041408d4041408c323232328b8a89888786858483828180,
  0x52452631090a864c2191194c842622931886a564320154a86420d610d458822a291b08565432160a4620c8a5204d0194a29882329561340562c86c280a5a858d0096fb2a19084d425316098620c8a4a84d0149a6980a2b12c5432106323232324041405340414094404140933232323251515353515192915151908f323232324041408e4041408d4041408c323232328b8a89888786858483828180,
  0x225432610cea86c42081148c41b3a293188205432106b8ac86421994d0580b329a03094f3541026b88ca462199094580f32128309cf2451036b4620a48d8cc54109b19828a134e543210632323232404140434041405240414090323232325051508f505150525051508e32323232404140434041408d4041408c323232328b8a89888786858483828180,
  0x1d298b210555341620c66ac2840f1508d841ea98a3102e4532601ae840ca62dd09418c5ba019328b02450361c6a6c2804f4d451809e2183290ae4350621b6ca86421a90d940862a103298aa4250361d48ac64030d4c51881520192b0c254321063232323241414343414150544141505432323232509550945093509250915090323232324141434341418f8e41418d8c323232328b8a89888786858483828180,
  0x5e3546102bc4a8c2074d50c984261aa08314c25410635ea86420d30d14418a61228831af4532106bc620ca8530c41518a6180aa314b3541062bc420ca8730841518e6100aa31cb2541063a62064ca8bc40c9519780992a3285432106323232324041409440414093404140923232323250515091505150905051508f323232324041408e4041408d4041408c323232328b8a89888786858483828180,
  0x1a15098c41a22993086954263106ea86420d3cd144189f12a0831c8543210672260ca8548c41518a9180aa314a3541062b4620c4a990945018f212820b1cc2541036bc620ac84f44c15099e818aa13265432106323232324041405340414092404140913232323250515053505150905051508f323232324041408e4041408d4041408c323232328b8a89888786858483828180,
  0x81148d84101a8a310234523160cca8c46033d5098c42dab21908585432160cca6c28053d4c59082dab1a090585341260b48ca46218d14984c322293018bc5243160c86a2c084f144d098352920318c054321063232323241414343414150524141509232323232505150915051505250515090323232324141434341418f8e41418d8c323232328b8a89888786858483828180,
  0x319b28a104e5432610c68ca4621394d0588352923018c05432160c6ac864213909458c3521ab010c04523160c6ac6824138c54990351a2b009403514260c68c4a26138850d943512a3009c02415360d42a6c049004c9518302923018c454321603232323241414343414152524141959432323232515193925151525251519190323232324141434341418f8e41418d8c323232328b8a89888786858483828180,
  0x16550d88432aa19083655342106baa86420d950d4841aea2990835d3542106b2420ca879484150db2900aa1b5d2105436ca204a86d7448150dae810aa1b615432106303130323031308e404140424041408d303130323031308c505150525051508b303130323031308a404140424041408930313032303130888786858483828180,
  0x544536210d08a642c11914c9843328a1183525432106d086a40c35d14c841b3182128b523452016a8420c8a7a0841158f4100a1b2d721045368c4208ca74848114da9010a1ab3f45321063131323231314090404140424041408f313132323131508e50525052508d508c313132323131408b404140424041408a31313232313189888786858483828180,
  0xca86ac421510d48582a1a290b05c5430621728a6420d890d48581c21a9083383452106ca420c86b888410d96a10821b2b82104356a824086cae04810d59c900a1ab494352106303130323031308f404140424041408e303130323031308d5151525251518c8b303130323031308a404140424041408930313032303130888786858483828180,
  0x232a1b1083e35460217c8a6c2416d508c5822aa190833e5436210b68a264c11514c481ad9a82130c535402168c420ca86f80858d51f0903229c521054367c420ca871448114da28109aa351543210631313232313140914042404240514090313132323131508f5051508e5051508d313132323131408c40424042408b408a31313232313189888786858483828180,
  0x10d50d88421aa131882b543261086a62c840ad4d058821a90b2182b524163056a264c80a514c98061a183290ab435062186840ca62ad09418c55a019328a9543261086620ca84acc54190959820b2929534162086420ca86ac854190d59020b29a95241630562064ca8a544c99014a019328c15432106323232324141509a414150994141509832323232509750965095509450935092323232324141919041418f8e41418d8c323232328b8a89888786858483828180
]

def CVerify7 (i : ℕ) : Bool := scan (octChecked 6 cr6 cr7 cj7 i) 0 (2^6)

def cr8 : Array ℕ := #[
  0, 2097152, 6291456, 14680064, 2167296, 4233728, 6330880, 2300416, 6461952, 14850560, 14916096, 14917120, 6402816, 6403968, 6466304,
  14792576, 14793472, 14921440, 6728448, 2570112, 6732544, 4667264, 6764416, 6798080, 6798208, 6799296, 14985984, 15054720, 15117056, 15149824,
  10992384, 15121152, 15153024, 15186688, 15187904, 31457280, 23108096, 19012096, 19044864, 19077632, 31627776, 31660544, 31693312, 17151872, 23505664,
  31763200, 31831936, 27735936, 27769600, 31930240, 31963008, 31963904, 31965120, 2252288, 14933504, 2375680, 6569984, 6701056, 6799360, 14958592,
  10895360, 15089664, 15155200, 15187968, 2514432, 2579968, 2612736, 6708736, 4677120, 6774272, 6807040, 15062688, 10903040, 15097344, 13065728,
  15162880, 15195648, 23316128, 19093152, 23322624, 23347200, 31735808, 25575424, 27672576, 29835264, 31965184, 19291648, 19357184, 19389952, 21454336,
  23551488, 25645568, 27742720, 29842944, 31940096, 2824704, 6986240, 7019008, 9083392, 15374848, 15407616, 15317760, 19438080, 19569152, 19601920,
  19602944, 21633536, 21666304, 23763456, 21699072, 23796224, 23797248, 25827840, 25860608, 27957760, 30087680, 2776576, 2874880, 6970880, 7069184,
  11165184, 15359488, 15425024, 15457792, 6942720, 6971392, 7036928, 11137024, 15331328, 11165696, 15360000, 7102464, 7233536, 7299072, 7331840,
  7237632, 7303168, 15491072, 13463552, 11427840, 13590528, 15687680, 15720448, 11431936, 11497472, 15626240, 13594624, 15691776, 19618304, 19652096,
  23812608, 30104064, 32235008, 23846912, 32108544, 25845760, 27942912, 32137216, 32235520, 19755008, 19816448, 19881984, 19914752, 21979136, 24076288,
  24109056, 28176384, 30240768, 32370688, 26107904, 28205056, 32399360, 32464896, 32497664, 26112000, 28209152, 26177536, 28274688, 28307456, 32403456,
  32438272, 30371840, 32468992, 32501760, 32471040, 32503808, 32504832, 38185728, 38218496, 36092672, 40286976, 40319744, 40352512, 65011712, 44195328,
  40255488, 40321024, 40353792, 44449792, 48644096, 46612480, 48709632, 48742400, 36134400, 38228480, 38231552, 40328704, 42360320, 44457472, 46620160,
  48717312, 56901632, 59129856, 61227008, 63389696, 36346368, 36379136, 38443520, 40540672, 40573440, 48929280, 48962048, 36331008, 36429312, 40525312,
  40590848, 40623616, 44719616, 46882304, 49012224, 36302848, 36331520, 40525824, 44691456, 49012736, 65662976, 53309440, 57536512, 53370880, 51372032,
  53436416, 53469184, 57630720, 57663488, 63922176, 66052096, 59666432, 61763584, 61829120, 65957888, 63926272, 66023424, 66056192, 63928320, 66025472,
  66059264, 3145728, 7340032, 15728640, 5282304, 7379456, 15768064, 7451392, 7514880, 15840000, 13806336, 15903488, 32505856, 22059520, 24156672,
  32617216, 28486400, 32680704, 7561216, 7593984, 13852672, 15949824, 3424256, 7618560, 3653632, 7847936, 16007168, 16236544, 16077312, 24203776,
  20176896, 22241280, 24338432, 24371200, 30629888, 32727040, 20201472, 24395776, 32784384, 33013760, 24465920, 7864320, 16252928, 16292352, 16515072,
  33030144, 20486656, 33141504, 24903680, 33292288, 33423360, 41069312, 66060288, 37208064, 41304064, 41402368, 45498368, 49692672, 49758208, 49790976,
  51634176, 64184320, 51658752, 53755904, 57950208, 60178432, 62275584, 64438272, 66568192, 37224448, 41418752, 49807360, 66584576, 54263808, 58458112,
  66846720, 62783488, 66977792, 67043328, 69933568, 86678016, 86710784, 74051584, 74440704, 74346496, 74412032, 82796544, 82829312, 103197440, 132120576,
  103422464, 103455232, 103488000, 70254592, 74448896, 82837504, 74560256, 99614720, 74670080, 80961536, 83058688, 70533120, 74727424, 70762496, 74858496,
  74956800, 83116032, 79052800, 83247104, 83312640, 83345408, 87310336, 91504640, 93732864, 95830016, 97992704, 100122624, 108114688, 133169152, 102236160,
  104333312, 108527616, 116916224, 108638976, 133693440, 119275520, 121372672, 125566976, 133955584, 127795200, 129892352, 134086656, 132055040, 134152192, 134184960,
  138549760, 142718848, 140918784, 136797696, 137042432, 141188608, 174473216, 170352128, 139500032, 147888640, 156277248, 142082048, 150470656, 150732800, 167247872,
  171004416, 175521792, 204151296, 208564224, 266338304
]

def cj8 : Array ℕ := #[
  0xccbb2a1908561c1950c86b0e2ca8640c171065432ac3932a188305c81950c582e42ca8602372106543ac39b2a108305cc19508582e62ca840237310654260b9932a0808dcc81950446e642ca800373210654ac3a329908305d0194c8582e82ca640237410653260ba13298808dd08194c446e842ca60037421065360ba1b290808dd0c1948446e862ca40037431065211ba19328800dd0c8194406e8642ca00274321065ac3ab21908305d4190c8582ea2c8640237510643260ba93218808dd48190c446ea42c860037521064360ba9b210808dd4c1908446ea62c840037531064211ba99320800dd4c8190406ea642c80027532106460baa3190808dd5018c8446ea82c640037541063211baa1318800dd50818c406ea842c60027542106311baa1b10800dd50c188406ea862c40027543106201baa19308009d50c818404ea8642c00175432106ac3b2a1908305d8150c8582ec2a8640237610543260bb12a18808dd88150c446ec42a860037621054360bb1aa10808dd8c1508446ec62a840037631054211bb192a0800dd8c8150406ec642a80027632105460bb22990808dd9014c8446ec82a640037641053211bb21298800dd90814c406ec842a60027642105311bb21a90800dd90c148406ec862a40027643105201bb219288009d90c814404ec8642a0017643210560bb2a190808dd9410c8446eca28640037651043211bb29218800dd94810c406eca42860027652104311bb29a10800dd94c108406eca62840027653104201bb299208009d94c810404eca64280017653210411bb2a190800dd9500c8406eca82640027654103201bb2a1188009d95080c404eca84260017654210301bb2a1908009d950c08404eca862400176543102013b2a1908005d950c80402eca864200076543210fffefdfcfbfaf9f8f7f6f5f4f3f2f1f0efeeedecebeae9e8e7e6e5e4e3e2e1e0dfdedddcdbdad9d8d7d6d5d4d3d2d1d0cfcecdcccbcac9c8c7c6c5c4c3c2c1c0bfbebdbcbbbab9b8b7b6b5b4b3b2b1b0afaeadacabaaa9a8a7a6a5a4a3a2a1a09f9e9d9c9b9a999897969594939291908f8e8d8c8b8a89888786858483828180,
  0xbabab21908581d5810c86c0eac286415e75610432b03ab12188579d58810c6bceac428615d75621043b03ab1a108579d58c1086bceac628415d75631042af3ab19208575d58c8106baeac642815c75632104b03ab21908579d5900c86bceac826415d75641032af3ab21188575d59080c6baeac842615c75642103af3ab21908575d590c086baeac862415c75643102aebab21908571d590c806b8eac864200264321075babb2a1908581d9410c86c0eca286415e76510432b03b292188579d94810c6bceca428615d76521043b03b29a108579d94c1086bceca628415d76531042af3b299208575d94c8106baeca642815c76532104b03b2a1908579d9500c86bceca826415d76541032af3b2a1188575d95080c6baeca842615c76542103af3b2a1908575d950c086baeca862415c76543102aebb2a1908571d950c806b8eca86420025432107699bb2a190842dd9410c8616eca28641027651043285bb292188409d94810c604eca42861017652104385bb29a108409d94c108604eca628410176531042813b299208405d94c810602eca64281007653210485bb2a1908409d9500c8604eca826410176541032813b2a1188405d95080c602eca842610076542103813b2a1908405d950c08602eca86241007654310280bb2a1908401d950c80600eca8642001674321056565656565656565656565656565656565656565656565656565656565656565dfdedddcdbdad9d8d7d6d5d4d3d2d1d0cfcecdcccbcac9c8c7c6c5c4c3c2c1c0bfbebdbcbbbab9b8b7b6b5b4b3b2b1b0afaeadacabaaa9a8a7a6a5a4a3a2a1a09f9e9d9c9b9a999897969594939291908f8e8d8c8b8a89888786858483828180,
  0xca3b2a1908649d9500c8724eca826419176541032c93b2a1188645d95080c722eca842615d63721054c93b2a1908645d950c08722eca862415d62731054c8bb2a190857585cc8152bac0e642a80363210754bdbb2a19085e5d9500c86f2eca826417876541032bcbb2a11885e1d95080c6f0eca842617776542103bcbb2a19085e1d950c086f0eca862417776543102bc3b2a19085ddd950c806eeeca864217676543210a3bb229908519d9140c868cec8a26414576451032a33b229188515d91480c68aec8a42614476452103a33b229908515d914c0868aec8a62414476453102a2bb229908511d914c80688ec8a64215c67532104a3bb2a1908519d9500c868ceca826414576541032a33b2a1188515d95080c68aeca842614476542103a33b2a1908515d950c0868aeca862414476543102a2bb2a1908511d950c80688eca864215c67432105963b2a19084a5d9500c8652eca82641287654103294bb2a11884a1d95080c650eca84261016732105494bb2a19084a1d950c08650eca862410167231054943b2a19084059c4c815202ce0642a80267321054646464646464646464646464646464646565656565656565656565656565656564646464646464646464646464646464cfcecdcccbcac9c8c7c6c5c4c3c2c1c0bfbebdbcbbbab9b8b7b6b5b4b3b2b1b0afaeadacabaaa9a8a7a6a5a4a3a2a1a09f9e9d9c9b9a999897969594939291908f8e8d8c8b8a89888786858483828180,
  0xc9bb2a19086499c84150f24ce402a875e62710543c9338812a1d7985c8150ebcc0e42a862362107543bfbb2a19085f9d950c086fceca862417d76543102bf3b2a19085f5d950c806faeca864217c76543210a53b1aa108525d8d5008692ec6a82414876354102a4bb1aa108521d8d5080690ec6a84217767542103a53b229908525d914c08692ec8a62414876453102a4bb229908521d914c80690ec8a64217767532104983b21a9084bdd90d40865eec86a241456725104397bb21a9085159c54810e8ace0a42875d67521043a53b2a1908525d950c08692eca862414876543102a4bb2a1908521d950c80690eca864217767432105983b29a1084bdd94d00865eeca68241456724105397bb29a1085159c50814e8ace0842a75d67421053983b2a19084bdd950c0865eeca86241456723105497bb2a19085159c4c81528ace0642a95d6732105495bb2a19084a59c84150e52ce402a87026721054394b38812a1c099c48150e04ce042a8603672105436363636363636363646464646464646463636363636363636565656565656565636363636363636364646464646464646363636363636363c7c6c5c4c3c2c1c0bfbebdbcbbbab9b8b7b6b5b4b3b2b1b0afaeadacabaaa9a8a7a6a5a4a3a2a1a09f9e9d9c9b9a999897969594939291908f8e8d8c8b8a89888786858483828180,
  0xca33882a1958185c150cac0c0e2a864c161075432c13b2a1908605d950c80702eca864218076543210a63b12a18852dd8950c0696ec4a86217d67543102a63b1aa10852dd8d5080696ec6a84217d6754210398bb192a085259c5500ca92ce0a82657867541032a63b22990852dd914c80696ec8a64217d6753210498bb2129885259c54c10a92ce0a6285786753104298bb21a9085259c54810e92ce0a428778675210439833882a195199c5410ca8cce0a28655e67510432a63b2a190852dd950c80696eca864217d6743210598bb2921885259c50c14a92ce0862a5786743105298bb29a1085259c50814e92ce0842a7786742105398338822995199c5014ca8cce082a655e6741053298bb2a19085259c4c815292ce0642a978673210549833881aa15199c4c150a8cce062a855e6731054298338812a1d199c48150e8cce042a875e672105439633882a1942d9c4150ca16ce02a8642367105432626262626363636362626262646464646262626263636363626262626565656562626262636363636262626264646464626262626363636362626262c3c2c1c0bfbebdbcbbbab9b8b7b6b5b4b3b2b1b0afaeadacabaaa9a8a7a6a5a4a3a2a1a09f9e9d9c9b9a999897969594939291908f8e8d8c8b8a89888786858483828180,
  0x2eac0ea86435860754321c23b2a190860dd950c8429aec2a86418167543201a6bb12a1886059d50c40a98ce0a86437e67543021a6bb1aa1086059d50840e98ce0a84637e67542031a63382a0995f99d5040ca94ce0a86437967540321a6bb2299086059d4c841298ce0a64837e67532041a6338298a15f99d4c410a94ce0a68437967530421a6338290a1df99d48410e94ce0a48637967520431a533828a195e59d4410ca8ece0a86436067504321a6bb2a19086059d0c841698ce0864a37e67432051a6338218a95f99d0c414a94ce086a437967430521a6338210a9df99d08414e94ce084a637967420531a533820a995e59d0414ca8ece08a6436067405321a6338190aa5f99cc8415294ce064a837967320541a533818aa15e59cc4150a8ece06a8436067305421a533810aa1de59c84150e8ece04a8636067205431a3b380aa195819c4150ca66ce0a8642c1670543216161626261616363616162626161646461616262616163636161626261616565616162626161636361616262616164646161626261616363616162626161c1c0bfbebdbcbbbab9b8b7b6b5b4b3b2b1b0afaeadacabaaa9a8a7a6a5a4a3a2a1a09f9e9d9c9b9a999897969594939291908f8e8d8c8b8a89888786858483828180,
  0x19967543210c2bb2a19086119d50c84308cea864038267543210c233aa18816099d50c48304cea860437f67543210c233aa1081e099d5084c304cea840637f67542310c133aa08195fd9d504c82fecea806437b67543210c233a990826099d4c850304cea640837f67532410c133a988215fd9d4c5082fecea608437b67534210c133a90821dfd9d4850c2fecea408637b67524310bfb3a882195ed9d450c82f6cea086437567543210c233a19082e099d0c854304ce8640a37f67432510c133a188295fd9d0c5482fece860a437b67435210c133a10829dfd9d0854c2fece840a637b67425310bfb3a082995ed9d054c82f6ce80a6437567453210c13399082a5fd9cc85502fece640a837b67325410bfb39882a15ed9cc55082f6ce60a8437567354210bfb39082a1ded9c8550c2f6ce40a8637567254310bdb3882a195d59c550c82eace0a86435867543210606160626061606360616062606160646061606260616063606160626061606560616062606160636061606260616064606160626061606360616062606160c0bfbebdbcbbbab9b8b7b6b5b4b3b2b1b0afaeadacabaaa9a8a7a6a5a4a3a2a1a09f9e9d9c9b9a999897969594939291908f8e8d8c8b8a89888786858483828180,
  0x2f6c8ea64217564573210b9bb2a19085b5d9500c86daeca826416876541032b6bb2a11885a1d95080c6d0eca842616676542103b6bb2a19085a1d950c086d0eca862416676543102b43b2a1908599d950c806cceca864219465743210a1bb2a19084e9d9500c8674eca8264136765410329d3b2a11884d9d95080c66ceca8426134765421039d3b2a19084d9d950c0866ceca8624134765431029b3b2a19084d1d950c80668eca864214764753210933b2a1908469d9500c8634eca8264118765410328d3b2a1188461d95080c630eca8426117765421038d3b2a1908461d950c08630eca8624117765431028c3b2a190845dd950c8062eeca8642160645732105454545454545454545454545454545460616062606160636061606260616065606160626061606360616062606160b1606160626061606360616062606160b054545454545454545454545454545454afaeadacabaaa9a8a7a6a5a4a3a2a1a09f9e9d9c9b9a999897969594939291908f8e8d8c8b8a89888786858483828180,
  0xb32bb190825bdd58d0086deeac682416e75634102b7bab1a1085b9d58d0806dceac684217764752103b4bab1a108595d58d0086caeac682416475634102b2bab1a108591d58d0806c8eac684215d64521073b333aa1081dbdd950c086deeca862416e76543102b7bb2a19085b9d950c806dceca864217753762104b4bb2a1908595d950c086caeca862416476543102b2bb2a1908591d950c806c8eca864215d536210749a33a29081cfdd950c0867eeca862413e765431029fbb2a19084f9d950c8067ceca864213d7654321092bab1a108491d58d008648eac682412375634102923ab1a10848dd58d080646eac68421446475210392bb2a1908491d950c08648eca862412376543102923b2a190848dd950c80646eca8642144537621048cbb2a1908459d950c0862ceca8624115765431028b3b2a1908455d950c8062aeca864215c6457210354545454545454545454545454545454636363636363636365656565656565656363636363636363bfbebdbcbbbab9b86363636363636363b7b6b5b4b3b2b1b054545454545454545454545454545454afaeadacabaaa9a8a7a6a5a4a3a2a1a09f9e9d9c9b9a999897969594939291908f8e8d8c8b8a89888786858483828180,
  0x8ba3b19082b4dd0d94085a6e86ca241646572410369ba1b290859195c5080ec8cae0842744654721038babb1908234dd4d90085a6ea6c8241646472510369ba9b210859191c5480ec8c8e0a427446457210328b9aa3108141cd518084a0e6a8c24115576321042839aa31084555d8c48122aaec6042901654210738bb3aa1081b4dd914c085a6ec8a6241645372610469bb2299085914dc58812c8a6e0c429445367210428ba31a908141d18d4084a0e8c6a2411567542103283a31a9084559d50480e2acea8042701563210748bb3a29081b4dd950c085a6eca86241644372610569bb2a19085910dc58816c886e0c42b444367210528bab1a108141d58d0084a0eac682411567452103283ab1a1084559d14480e2ace8a0427014632107528bb2a1908141d950c084a0eca862411557362104283b2a19084555cd848122aae6c042901354210761dbb2a19080e1d950c08470eca8624037765431021c3b2a19080ddd950c8046eeca864210065472103545454545454545454545454545454546363636363636363c7c6c5c4c3c2c1c06363636363636363bfbebdbcbbbab9b86363636363636363b7b6b5b4b3b2b1b054545454545454545454545454545454afaeadacabaaa9a8a7a6a5a4a3a2a1a09f9e9d9c9b9a999897969594939291908f8e8d8c8b8a89888786858483828180,
  0x51d951cc8428ec8ae642133654732109333aa1908329d9140c8594ec8a2640c576451032653b229188315d91480c58aec8a42612567543210653b229908315d914c0858aec8a6241256754231062bb2299084959d504c824acea806432c657432109333a29908329d9500c8594eca82640c576541032653b2a1188315d95080c58aeca842612567453210653b2a1908315d950c0858aeca86241256745231062bb2a19084959d144c824ace8a06432c647532102abb2a19080fdd9500c847eeca826403a765410321fbb2a11880e9d95080c474eca8426051675432101fbb2a19080e9d950c08474eca8624051675423101d3b2a19081459d504c80a2cea806430b6547321054545454545454545454545454545454606160626061606360616062606160b2606160626061606360616062606160b1606160626061606360616062606160b054545454545454545454545454545454afaeadacabaaa9a8a7a6a5a4a3a2a1a09f9e9d9c9b9a999897969594939291908f8e8d8c8b8a89888786858483828180,
  0xc63b22990859595c500cacacae082654565471032c63b2a190859591c540cacac8e0a2654564571032c43b2a19081418551c0c8a0c0a8e26502654107328c33aa0819355d914c805aaec8a6420d47645321063bb229188319d9148c058cec8a4621236754310263bb229908319d914c8058cec8a6421236754210361bb2299084599d5040ca2ccea8026528657410328c33a28819355d950c805aaeca86420d47654321063bb2a1188319d9508c058ceca84621236745310263bb2a1908319d950c8058ceca86421236745210361bb2a19084599d1440ca2cce8a026528647510321d33aa081914dd950c804a6eca8642052765432101ebb2a11880f1d9508c0478eca8462115563721041ebb2a19080f1d950c80478eca8642115562731041cbb2a19080e19d5040c870cea80265016547103254545454545454545454545454545454626262626363636362626262bbbab9b8626262626363636362626262b7b6b5b4626262626363636362626262b3b2b1b054545454545454545454545454545454afaeadacabaaa9a8a7a6a5a4a3a2a1a09f9e9d9c9b9a999897969594939291908f8e8d8c8b8a89888786858483828180,
  0x2d2cae086434665470321b4b2382990d19915c0c84a2c0a8e6430b654073218d33aa0190b59d914c84192ec8a2640c87645132064bb229188321d9148c4188ec8a4261246754302164bb229908321d914c84188ec8a62412467542031623b2299084919d5040ca32cea8064329657403218d33a28190b59d950c84192eca82640c87654132064bb2a1188321d9508c4188eca84261246745302164bb2a1908321d950c84188eca862412467452031623b2a19084919d1440ca32ce8a064329647503211fb3aa0190951d950c8407ceca8264053675432011f3b2a118814d9d50c4087acea8064250675430211f3b2a190814d9d50840c7acea8046250675420311eb3aa00991419d5040c876cea806430265470321545454545454545454545454545454546161626261616363616162626161b5b46161626261616363616162626161b3b26161626261616363616162626161b1b054545454545454545454545454545454afaeadacabaaa9a8a7a6a5a4a3a2a1a09f9e9d9c9b9a999897969594939291908f8e8d8c8b8a89888786858483828180,
  0xcb3b2a19085bd91c540cadec8e0a2657864751032c633a2881934d905d40c9a6c80ea2655e64510732b433aa08195c5d950c806e2eca864217076543210b5bb2a11885a9d9508c06d4eca846216e67543102b5bb2a19085a9d950c806d4eca864216e67542103b3bb2a19085959d5040cacacea8026591657410329b33a28819505d950c80682eca8642140765432109c3b2a11884ddd9508c066eeca846213e674531029c3b2a19084ddd950c8066eeca864213e674521039abb2a190849191c540ca48c8e0a265456475103262b3a288193219d144c8190ce8a0642d4674532106233a288193199d144c098cce8a062564536271046233a28811b199d14480d8cce8a0427645263710461b3a2881914191c540c8a0c8e0a2655d645710325454545454545454545454545454545462626262636363636262626265656565626262626363636362626262b7b6b5b4626262626363636362626262b3b2b1b054545454545454545454545454545454afaeadacabaaa9a8a7a6a5a4a3a2a1a09f9e9d9c9b9a999897969594939291908f8e8d8c8b8a89888786858483828180,
  0xb32338190ade591d40c862e8ce0642b6064507321b6b3aa0190dc9d950c842d8eca826417167543201b63b2a11885c59d50c40ad6cea806436f67543021b63b2a19085c59d50840ed6cea804636f67542031b5b3aa00995bd9d5040cad2cea8064392657403219d33a28190d09d950c84272eca8264141674532019cbb2a11885059d14c40a70ce8a06433f674530219cbb2a19085059d14840e70ce8a04633f674520319c33a280994fd9d1440ca4ac8e0a64346647503216533a28190b599d14c84192ce8a0642d56745320164b3a281893559d14c4098ece8a0642d36745302164b3a28109b559d14840d8ece8a0462d36745203163b3a2809934d9d1440c8a2c8e0a6435e6457032154545454545454545454545454545454616162626161636361616262616165656161626261616363616162626161b3b26161626261616363616162626161b1b054545454545454545454545454545454afaeadacabaaa9a8a7a6a5a4a3a2a1a09f9e9d9c9b9a999897969594939291908f8e8d8c8b8a89888786858483828180,
  0x2fecae864217b65437210ab3b2a1908549d950c086a4eca862413656271043a93b2a19084d9585c810e6cac0e42874a657432107abb2a19083cdd950c085e6eca86240f17654310279bb2a19083c5d950c805e2eca86420ef7654321056bb29a108295d94d00854aeca68240a27653410252bb29a108289d94d080544eca68421665647210356bb2a1908295d950c0854aeca86240a27654310252bb2a1908289d950c80544eca864216656372104473b2a1908219d950c0850ceca862411856271043433b2a1908461585c810e30ac0e4287796543721053535353535353535454545454545454535353535353535360616062606160a960616062606160636061606260616064606160626061606360616062606160a8535353535353535354545454545454545353535353535353a7a6a5a4a3a2a1a09f9e9d9c9b9a999897969594939291908f8e8d8c8b8a89888786858483828180,
  0xcc3b2a19085c995c50c82e4cae086438065743210a9bab21908359945d0c81acca0e86437d65432107a9bb2a1908359585d0c81acac0e86437d564321077cbb2a19083ddd950c805eeeca86420f67654321059bb2921882bdd9490c055eeca48620ae7652431059bb29a1082bdd94d08055eeca68420ae7653421048bb29920823dd94c90051eeca64821706547321059bb2a19082bdd950c8055eeca86420ae7654321048bb2a118823dd9508c051eeca84621706537421048bb2a190823dd950c8051eeca86421706527431043bb2a190815195c50c80a8cae086437c6543271052525252535353535252525254545454525252525353535352525252abaaa9a862626262636363636262626264646464626262626363636362626262a7a6a5a452525252535353535252525254545454525252525353535352525252a3a2a1a09f9e9d9c9b9a999897969594939291908f8e8d8c8b8a89888786858483828180,
  0xb6ab380a1960595d0c80634ace028657e65432071aa3b2a190850995c50c8194ac0e28654b657432017dbb2a19083e9d950c841f0eca86420f7675432015b3b2921882d5d9490c4162eca48620b0765243105b3b29a1082d5d94d084162eca68420b07653421049bb299208249d94c904120eca6482171654732015b3b2a19082d5d950c84162eca86420b07654321049bb2a1188249d9508c4120eca84621716537420149bb2a1908249d950c84120eca864217165274301443b2a190835995c50c807eace028657d65432701525252525353535352525252545454545252525253535353525252526161a7a6616162626161636361616262616164646161626261616363616162626161a5a452525252535353535252525254545454525252525353535352525252a3a2a1a09f9e9d9c9b9a999897969594939291908f8e8d8c8b8a89888786858483828180,
  0x13165327410a8bab208194e194dc904270ca4e68213065324710a8bb2a19084e1585c10ca70ac0e2865305610473275bb2a190824d9d4c904126cea64802916753241049abb082193a5d9508c05d2eca84620e67564102349abb08211ba5d950c805d2eca86420e67564103248abb08219399d950c805cceca8642167654732104d3b2a1908201d59004c900eac820647c75641032403b2a11881fdd9508c04feeca84620c456731042403b2a19081fdd950c804feeca86420c4567210433e3b2a190831195c4c90188cae064832f6532471052525252535353535252525254545454525252525353535352525252606160a860616064606160646061606460616064606160a7606160a6606160a5606160a452525252535353535252525254545454525252525353535352525252a3a2a1a09f9e9d9c9b9a999897969594939291908f8e8d8c8b8a89888786858483828180,
  0xb1bab10a18589d58850c2c2eac426816f64537021b0bab10a185bd8d51c08718ca0e86439265430721b1bb2a1908589d950c842c2eca862416f52617043b0bb2a19085bd4589c10f18ac0e42879256210743a933aa1810cf1d950c84244eac248612175612430913ab10a18485d58850c228eac428611375621430913b29a108485d94d08423eeca682411e765341208fbb29a108479d94d084222eac426816564537021913b2a1908485d950c8423eeca862411e765431208fbb2a1908479d950c84222eac4286165635470218a3b2a190844dd950c84222eca86241655261704388bb2a19085954589c10f10cae0864391654370215353535353535353545454545454545453535353535353536161626261616565616162626161afae616162626161adac616162626161abaa616162626161a9a8535353535353535354545454545454545353535353535353a7a6a5a4a3a2a1a09f9e9d9c9b9a999897969594939291908f8e8d8c8b8a89888786858483828180,
  0xb42b3810a1df995d0c08630ace042877965430721aabb2a19084f19d50c84244cae0486341657243019132b80a1950595c50c098aac0e4287496574302179b3aa1810bd1d950c841e4eca86240b056724310793b2a19082c159c50c81e0eca864216243621750563b29a10824959c850c148eca68240a376534120523b29a10828dd94d084142eca684216f65473021563b2a190824959c84d0148eca86240a376543120523b2a190828dd950c84142eca864216f6537402146bb2a1908231d950c8410aeca86240d56572430142bb2a190835595c50c0874ace042877865437021535353535353535354545454545454545353535353535353616162626161abaa616162626161636361616262616164646161626261616363616162626161a9a8535353535353535354545454545454545353535353535353a7a6a5a4a3a2a1a09f9e9d9c9b9a999897969594939291908f8e8d8c8b8a89888786858483828180,
  0x77a31ba908599194c841ecc6ca8420f9465437210cc2bb10821d8d9d50c842c6cea864039665724310b1b3aa188165995c50c832ccae086439365743210ab33aa19085559d50c842aacea864035157621043aab3aa18815455d84810ea2aec042873b76543210aa2bb10821c81d94d008640eca682411d76534102903b29a108475d94d08063aeca684216964537210aa2bb1081a481d950c08640eca862411d76543102903b2a1908475d950c8063aeca864216963547210a9abb10821c49d950c08624eca862418c65724310893b2a190863195c50c8318cae086439265437210535353535353535354545454545454545353535353535353606160626061606560616062606160ab60616062606160aa60616062606160a960616062606160a8535353535353535354545454545454545353535353535353a7a6a5a4a3a2a1a09f9e9d9c9b9a999897969594939291908f8e8d8c8b8a89888786858483828180,
  0xb1b2b882195c595c50c0ae2cae086257d65743102892b388121b55945d0c09aaca0e86257865431072a8ab390821c8595c490c242cae0486340657243108a32b88219321585c90c190ac0e4863486574310278b3aa18812c15d890c4160aec48602ae576243107833aa18813b9d950c805dceca86421704362751055bb29a1082a9d94d080554eca68420a976534210732b3a0811a81d94d080540eca684216e6547310255bb2a19082a9d950c80554eca86420a976543210732b398812281d950c80540eca864216e653741023e2b390821a2dd950c80516eca86420d465724310423b2a190814d95c50c08a6cae08625776543710253535353535353535454545454545454535353535353535362626262afaeadac62626262636363636262626264646464626262626363636362626262abaaa9a8535353535353535354545454545454545353535353535353a7a6a5a4a3a2a1a09f9e9d9c9b9a999897969594939291908f8e8d8c8b8a89888786858483828180,
  0xb0b2b881a15a995c4d00ad4cae0682548653741028eabb12081c795d8904c23caec480633e6537410288ab388121b19945cd0098cca0e682545653410728eb3a9a0814799d4d04823ccea680433e5627410388b2b881a1319585c900d8cac0e482745562410735133a9a08128d9d4d048146cea68042a96753421050b3a9a0812819d4d040940cea68024d44326751050abb12081a815d89040d40aec48026d442357610743b2a190839dd950c805ceeca8642164654731024ebb2a1908271d950c80538eca864209b76543210413ab21188205d5908c0502eac846212365374102413b2a1908205d950c80502eca8642123562741033ebb2a19080f195c4d00878cae06825446534710253535353535353535454545454545454535353535353535362626262b3b2b1b06262626264646464626262626464646462626262afaeadac62626262abaaa9a8535353535353535354545454545454545353535353535353a7a6a5a4a3a2a1a09f9e9d9c9b9a999897969594939291908f8e8d8c8b8a89888786858483828180,
  0x52994dd084268ace642094765347210aa2b390821c899d4d084244cea6840338657234109133a9a0814e195c4d08270cae06843306573421056b3a9a1082b19d4d084158cea68402ab675342105633a9a0812ad9d4d048156cea680433b36475210753b2a190824159c8500d20ace40826a156724103482b388211a8559c5080d42ace0842769654732104f3b2a1908265d950c08532eca862409d675342104cbb2a19082759d4d04813acea680432565374210442b390821a1559c8410d0aace40286c76572341042ab388121b1d95c4d0818ecae06843466534721053535353535353535454545454545454535353535353535360616062606160aa6061606260616064606160626061606460616062606160a960616062606160a8535353535353535354545454545454545353535353535353a7a6a5a4a3a2a1a09f9e9d9c9b9a999897969594939291908f8e8d8c8b8a89888786858483828180,
  0x304cae864217f65432710ab2b3882194e9585c10ca74ac0e28654c657432107e3b2a19083ed9d50c841f6cea86402f9675432105bbb2921882c9d9490c0564eca48620f1567431025bbb29a1082c9d94d080564eca68420f15674210375b3aa190829559c500c94aace0826568564710325bbb2a19082c9d950c80564eca86420f15673210475b3a9a10829559c4c1094aace06285685637104275b3a9218829559c4810d4aace042876856271043472b388219469585c10ca34ac0e28657e6543271052525252535353535252525254545454525252525353535352525252606160a560616062606160636061606260616064606160626061606360616062606160a452525252535353535252525254545454525252525353535352525252a3a2a1a09f9e9d9c9b9a999897969594939291908f8e8d8c8b8a89888786858483828180,
  0x77a39b290858995c850c2c4cae408637065724310b132b882195c195c50c82e0cae086437c657432109dabb2190844d59c850c226ace40862d46527431089ab388219351945d0c81a8ca0e864377654321079db3aa190844d95c850c226cae40862d45627431089b2b88219351585d0c81a8ac0e8643775643210777b3aa19085890dc85942c486e40ca37043726510b121b883295c10dc59482e086e0ca437c437652109d9ba3290844cd1c859422668e40ca2d443276510899a3883293510c5d9481a8860eca4377436521079da39b290844d0dc859422686e40ca2d43427651089a1b88329350d05d9481a8680eca43773465210744bb2a190820dd950c08506eca86240526572431041bb2a190814995c50c80a4cae086437665437210535353535353535354545454545454545353535353535353b7b6b5b4b3b2b1b0636363636363636364646464646464646363636363636363afaeadacabaaa9a8535353535353535354545454545454545353535353535353a7a6a5a4a3a2a1a09f9e9d9c9b9a999897969594939291908f8e8d8c8b8a89888786858483828180,
  0x130654372109dab3a1908495914dc8424ac6a8e4212c65437210a9ab390821c519d50c84228cea8640335657243108a33aa18814d595c50c826acae086432b657432104733aa19082359d50c8411acea864027c5762104346b3aa18811f15d84810cf8aec042868967543210442bb1082193dd94d00849eeca68240826754321027bb29a1082099d50c48104cea860431965473210442bb1081a13dd950c0849eeca86240826753421027bb2a19082099d4d048104cea68043196537421043abb10821a1159c8410d08ace40286c365724310422b388121b0d95c50c8186cae08643296543721053535353535353535454545454545454535353535353535360616062606160ac60616062606160ab60616062606160aa60616062606160a960616062606160a8535353535353535354545454545454545353535353535353a7a6a5a4a3a2a1a09f9e9d9c9b9a999897969594939291908f8e8d8c8b8a89888786858483828180,
  0x531949d0c426cace420874a65243710aaab3882194e595c490c272cae0486331657243105bb3a921882d99d490c416ccea48602b36752431076bb2a19082c559c50c0962ace08624f056743102543b29a108299d94d08054ceca68420ab6572431049ab38821929159c500c948ace082656b65472310543b2a1908299d950c8054ceca86420ab6572341049ab3881a129159c4c10948ace062856b653724104d33a9218826559c4810d32ace04286c55672104346ab38821932595c490c192cae04863496524371052525252535353535252525254545454525252525353535352525252606160a6606160636061606360616064606160646061606360616063606160a5606160a452525252535353535252525254545454525252525353535352525252a3a2a1a09f9e9d9c9b9a999897969594939291908f8e8d8c8b8a89888786858483828180,
  0x2d8cae048634b65274301902b3810a1d05949d0c0592ca0e486349652430719032b80921d05585d0c0992ac0e286549561430725933a92180ad59d490c4162cea48602af6752430158abb0a1812bd5d850c09d8eca86420ee657432015333a92180a9dd94d0841d2aec82604aa6572430174b3aa1180aa959c50c093eeca684216a654723015333a91a00a9dd950c841d2aec62804aa6572340174b3a99200aa959c4d0093eeca864216a653724014032b900a1a29d950c8409eace04286c85672143027b2b80921b2195c490c07ccae048634865243701525252525353535352525252545454545252525253535353525252526161a9a86161636361616363616164646161646461616363616163636161a7a66161a5a452525252535353535252525254545454525252525353535352525252a3a2a1a09f9e9d9c9b9a999897969594939291908f8e8d8c8b8a89888786858483828180,
  0x2d6cae0684349653740218eab38190a4fd94dd00858eca0e684346653407219033a9a010c859d4d08423ecea6804337657234018fb3a9a0094dd95c4d00988ac0e42872f6573402152b3a9a010a495d8850c148cea68042aa675342015233a9a0092a99d4d0409ccaec842071334621750482bb10a01a3d5d88500d3eaec48206a0567241034fabb0a101a8159c5080dd0cea8604365654730214cb3a9a010a295d8850c0feaec428069c675342013fabb09201a719d4d040904cae60843246537402127b3a9a010a2d59c8500cfceca86240c6657234013f3b2a190831995c4d0087acae068434565347021535353535353535354545454545454545353535353535353616162626161adac61616262616164646161626261616464616162626161abaa616162626161a9a8535353535353535354545454545454545353535353535353a7a6a5a4a3a2a1a09f9e9d9c9b9a999897969594939291908f8e8d8c8b8a89888786858483828180,
  0x2cecae086432f65437021892bb10821c4d5d8850c222aec42087246453702188abb1081a4918d51c08586ca0e864329654307218933aa1810c4d9d50c84222cea86043245261704388b3aa18094914589c10d86ac0e428729562107434333aa1810a319d50c8410acea860428b6754320142b3aa180922d9d50c40908cea86042836754302142abb10821a2d5d88500cfccea8604281675432013f33aa18092059d50c408facea86043166547302142abb1081a22d5d884c10fccea6804281675342013f33a9a0092059d4d0408facea680431665374021422bb10821a0d5d88410cfaaec4208716562710433eabb09021c59585c810c72cae086432865437021535353535353535354545454545454545353535353535353616162626161b1b0616162626161afae616162626161adac616162626161abaa616162626161a9a8535353535353535354545454545454545353535353535353a7a6a5a4a3a2a1a09f9e9d9c9b9a999897969594939291908f8e8d8c8b8a89888786858483828180,
  0x4e9950c1c871aeca864215556473210c4bb2a19084e5950c085ea4ca6e80433665437021693b2a1908345d950c8419ceca86240cd76543120673b2a1908335d950c84196eca8642120654730212f3b2a1908175d950c840b4eca8624059765431202d3b2a1908165d950c840aeeca86421225637421025bb2a1908129d950c8408aeca86240447654312022bb2a1908111d950c84082eca864214156342170434343434343434350515052505150545051505250515063505150525051509e43434343434343436161626261619d9c61616262616163636161626261619b9a4343434343434343505150525051505450515052505150995051505250515098434343434343434397969594939291908f8e8d8c8b8a89888786858483828180,
  0x1eaca6e8421736543721056ab1ba1085b5590dc8415aca6e84216d6543721072bb2a1908389d950c085c4eca86240df76543102713b2a190837dd950c805beeca8642198465210734c3b2a19083499d50c841a4cea8640295765431026933aa1881255d950c8052aeca86420ea653472103dbb2a19081ddd950c084eeeca8624075765431023bbb2a19081d5d950c804eaeca86421726543210743434343434343435051505250515054505150525051509d505150525051509c43434343434343436061606260616064606160626061609b606160626061609a4343434343434343505150525051505450515052505150995051505250515098434343434343434397969594939291908f8e8d8c8b8a89888786858483828180,
  0x14365437210ab2b2399084e958d1c842acca6e84213a654372104c33aa19081795d8d0840bcaec6840258756341022f2bb1a081161d58d0804b0eac6842154465210374c2bb1a1081799d50c840bccea8640258765431022f33aa1881161d950c804b0eca864215435621047263b2a1908119d950c0848ceca862404276543102233b2a1908109d950c80484eca864214265432107434343434343434350515052505150545051505250515063505150525051509c4343434343434343606160626061609b6061606260616063606160626061609a4343434343434343505150525051505450515052505150995051505250515098434343434343434397969594939291908f8e8d8c8b8a89888786858483828180,
  0x4d9950c41c8b06ea4c20859375261402c9ba93020d45194841ccae6ea4c20856735264012b39a932084e158d1c8426c6a4c20e934654371024ab3aa1881341d950c805a0eca86420cf7654321024b9a93208121cd49900490e6a4c8211d654731022c33aa18811659d50c480b2cea8604351235410762bb3aa1881159d950c804aceca86421385362741024bb2a1908121d950c80490eca864211d3527610421bb2a1908101d950c80480eca864213f5634271043434343434343435051505250515054505150525051506350515052505150a2434343434343434362626262a1a09f9e6262626263636363626262629d9c9b9a4343434343434343505150525051505450515052505150995051505250515098434343434343434397969594939291908f8e8d8c8b8a89888786858483828180,
  0x78b29ba0815a1950c41cb1acea8620459365172402c9b283920aad58dd084316eca864204436517240221b283920dad590dc84144ca6e820566654371026fb3aa188138dd950c805c6eca864216342510763703b2a1908379d950c805bceca8642196546273102c32b9a0813359d50c4819acea86042cf6754321065b3aa18811218d45d00890c6a0e824a1356241073cbb2a19081e1d950c804f0eca8642161425107633b3b2a19081d1d950c804e8eca864216f564327104343434343434343505150525051505450515052505150a350515052505150a24343434343434343626262626464646462626262a1a09f9e626262629d9c9b9a4343434343434343505150525051505450515052505150995051505250515098434343434343434397969594939291908f8e8d8c8b8a89888786858483828180,
  0x2e6cae086438365743210932b382190e05950c841e4ccae0864381564321077f3b2a19083f5d950c84170eca28640fa657432105c3b2921883e995d0c481dacae86042f4657432105c3b29a1083e995d084c1dacae84062f46574231076b2ba08193d195d04c81d4cae8064372654732105c3b2a19083e995cc8501dacae64082f46573241076b2b988213d195cc5081d4cae60843726537421076b2b90821bd195c850c1d4cae4086372652743107532b882195c9945d0c80aacae086438065432170515152525151535351515252515154545151525251515353515152525151a5a4616162626161636361616262616164646161626261616363616162626161a3a2515152525151535351515252515154545151525251515353515152525151a1a09f9e9d9c9b9a999897969594939291908f8e8d8c8b8a89888786858483828180,
  0x1c0a6ce08429236521740cbbb2a190835994d1c840eca6ce08428c56374210c53b2a190835594d0841eb6eca864212156437210a83b2a1908228d9485d029ceca86420c8653472106ebb2a19082bd0855d80db6eca86240aa421567036dbb2a19082a904959c0db0eca864211356473210252b39a1081cdd950c840dceca862406d76543120373b2a19081b5d950c840d0eca864208b36521407323b2a190823d085d580cc2eca86240a04215670330bb2a190828104959c0cbeeca86420d46534217043434343434343435151525251516464515152525151a5a4515152525151a3a243434343434343436161626261616464616162626161a1a06161626261619f9e43434343434343435151525251519d9c5151525251519b9a5151525251519998434343434343434397969594939291908f8e8d8c8b8a89888786858483828180,
  0x32ecea864219076534120c83b29a108445194841cf2ecea684219076543120c83b2a1908444d94841d31eeca864218e76543120c73b2a1908621950c85c1428a0ce426c754063721509a83390a31d4c191c84740a8642ec5150436721209ab8310a5399d50c8421aeca682410c7653412086bb29a108431d94d084104a08e6c42c35406732120a2b83109d399d4d08421aeca862410c7654312086bb2a1908431d950c84104a06e8c42c35306742182bb2a190817d15d8084e08eca862410376543120823b2a190840dd950c8407aa086ec4250504367214343434343434343515152525151606551515252515160655151525251516065434343434343434360a960a860a760a660a560a460a360a260a160a0609f609e43434343434343435151525251519d9c5151525251519b9a5151525251519998434343434343434397969594939291908f8e8d8c8b8a89888786858483828180,
  0x52e4268ca08f4652170314b90a1b2823cd9485c131ecea8642054654372106c232b8109a2d19485c0db06cae04288b365217042fa32b810994d950c841db08ace04268b456217036c1ab3810a22cd5885c10be8ace0426535643210714bb29a10823d08595c0db0842e0ca68b421657036c20938329a2d04995c0c4eeca68420834652107314bb2a190823cc8595c11b0642e0ca88b321657046c1893832a22cc4995c104eeca864208336521074c7938a1b28150850dd940be842e0ca653214365072fa093832994c490d941c0eeca8642052654321704343434343434343515152525151a9a8515152525151a7a6515152525151a5a44343434343434343616162626161a3a2616162626161a1a06161626261619f9e43434343434343435151525251519d9c5151525251519b9a5151525251519998434343434343434397969594939291908f8e8d8c8b8a89888786858483828180,
  0xe856473021742b1ba0108f5590c1c8714cea8642024735061241239a8310a1f5591cc08714cea684202474506123123a2831099f558dd0084be8eac04260621643075030932183a8e5950c85c1d0a80ec6423d54603721742983b2108f54d811c847aa086ce423b56430721c523a8310997d9d50c84048eca682400673560124123b29a108019cd580850faa80ec6423954607321c51ba8310a17d9d4d084048eca862400674560123123b2a1908019d158084cfaa60ec84239536074212fa3a8310981d9d50c8400ceca862400576543120033b2a1908015d950c84072a086ec423856430721434343434343434351515252515160ac51515252515160ab51515252515160aa434343434343434360a960a860a760a660a560a460a360a260a160a0609f609e43434343434343435151525251519d9c5151525251519b9a5151525251519998434343434343434397969594939291908f8e8d8c8b8a89888786858483828180,
  0x522b1a3810b2594d05c809062c4ae088556374021201ab3890231d94d049c2b4eca864211f56437021a7bb2a19081fcd9485c121acea68240c4653471206e3b2a190836d9d50c480c8840a2ec790264153706d3b2a1908365d950c841aeeca86421115647302122ab39a0109b99d4d0480e4eca864207176543210363b2a19081add950c840ceeca864207e5634702131bb2a190836108581d4cc2ace860426276543210303b2a1908431519c408c48cea68240c6653412704343434343434343515152525151606451515252515160a351515252515160a2434343434343434360626062606460646062606260a160a060626062609f609e43434343434343435151525251519d9c5151525251519b9a5151525251519998434343434343434397969594939291908f8e8d8c8b8a89888786858483828180,
  0x27d1949c40d3e6ca4e2083e65431720388b212b981f9591cc084e22c64ae807e56374021822bb218108f5950c49c0e20a84ce627e6547312038829933a09f994dd048208cea862403d56430271143b29a1081859d50c480c2aec8604224214063753033aa1890099d58d08044ceca684207d46521073143b2a19081859d4d0480c2aec6804224213064753033a9a090099d590c8044ceca864207d3652107404bb2a190817d08581d4cbe840a2ec70316243750043b2a19080195d90c0840ccea862403c65431270434343434343434351515252515160a651515252515160a551515252515160a443434343434343436062606260a360a26062606260a160a060626062609f609e43434343434343435151525251519d9c5151525251519b9a5151525251519998434343434343434397969594939291908f8e8d8c8b8a89888786858483828180,
  0xf084ea2c06aa56347201c833a9a09032194d05c809084e2ac066d274153606b9b2b810a22d58dd0804e24e82ac6070724516301231a8389231994d0481eb2eca8642137546237016c9ab38120a7158d1c80618cea6824124564320713c2b3a1900aa90855d80f204e82a6c0c8241537606cb3aa18902710855d80e184e82a6c12442516073242b39a1009b59d4d0480e2cea68420707654321035b3a9a0901a9d950c8404c6ca0e42881563472016b8923831aa2d085d580c484280e6cac6241536071332b9a0812050855d80c0cc6ae0249235643270143434343434343435151525251516464515152525151a9a8515152525151a7a64343434343434343626262626464646462626262a5a4a3a262626262a1a09f9e43434343434343435151525251519d9c5151525251519b9a5151525251519998434343434343434397969594939291908f8e8d8c8b8a89888786858483828180,
  0x61595d0c84308ca86420f84564321077fbb2a19082e9d9410c8574eca28640fc657432105d3b2921883f195d0c481f8cae86042f5657432105d3b29a1083f195d084c1f8cae84062f5657423107e32ba08193d595d04c81eacae8064373654732105d3b2a19083f195cc8501f8cae64082f5657324107e32b988213d595cc5081eacae6084373653742107e32b90821bd595c850c1eacae4086373652743107ab2b882195cd945d0c82e6ca0e8643836543210750515052505150535051505250515054505150525051505350515052505150a260616062606160636061606260616064606160626061606360616062606160a150515052505150535051505250515054505150525051505350515052505150a09f9e9d9c9b9a999897969594939291908f8e8d8c8b8a89888786858483828180,
  0x1c0a8ec064278326517043c18b29382448d94841d052c4268ea074326517043a18b2938263194d085c1e08a0ec4276b5460372167822b9b10c74d581085d428a0ec4276954603721c5ab3a1810d6d9d50c842b4cea864215967543210ad33aa18905659d50c481cc08ac426f67546073212ba2b83109d419d4d08429ecea68420d945760231a7b3a9a09036515d804ca5aeca864211136521047953b2a190836115d8084ce20a84ec6262054276313882a0bb191881505d8c9d0a80ce643655460372143434343434343435151525251516064515152525151606551515252515160654343434343434343606460646064606460a560a460a360a260a160a0609f609e43434343434343435151525251519d9c5151525251519b9a5151525251519998434343434343434397969594939291908f8e8d8c8b8a89888786858483828180,
  0x4823290b81a40d9485c107eac860e428546521073429b29083a0e9590dc08654cea864204f564370219533a9a10813d58d1c0860acea864203e65437210153b29a1081919d50c840c6cea86420d71246073531b3aa189035c85181cd4d08ca0e4268446521073153b2a19081919d4d0840c6cea68420d71236074531b3a9a09035c84d81d14d06ca0e4288436521074053b2a190863c9850dd4012cea864218e1624375004b3aa18906389850dd40be8ca0e4265365432170434343434343434351515252515160a351515252515160a251515252515160a1434343434343434360616062606160a0606160626061609f606160626061609e43434343434343435151525251519d9c5151525251519b9a5151525251519998434343434343434397969594939291908f8e8d8c8b8a89888786858483828180,
  0x51329a3881461950c41c8846aec42084437526140221ba93020c75950dc40b12cea8620456635174022b31a83a0927558dd0840826ea4c2084037526104201ba9300a31d58d1c842306a4c20e917654371023ab3aa1881309d950c80584eca864216142510673cba2b930819d19d50c408e8cea860258c546273102133aa18811119d50c48088cea860431d3526710420b3aa18811019d50c40880cea86024c753627410cb92ba18831d0dd498410e86ea4c0298c52347610c522b930818d5d950c8046aeca86420d3563427104343434343434343505150525051505450515052505150a750515052505150a6434343434343434362626262a5a4a3a262626262a1a09f9e626262629d9c9b9a4343434343434343505150525051505450515052505150995051505250515098434343434343434397969594939291908f8e8d8c8b8a89888786858483828180,
  0x79b29ba010db5950c1c84b06ca0e428ac56374210211ab3810a5b1590dc8414aca6e804368654370217133aa1810b91d950c841c2eca86240e36754320170bb2a190838d9d50c409c0cea8604363564732102f2b39a1083459d50c8419ccea86042d0675432016733aa18093419d50c40892c6a0e84290356214073d3b2a190837559d0c841b8ace86402c2675432016e2b3a18813099d50c40b2e8ac0e427715643217043434343434343435051505250515054505150525051509f505150525051509e434343434343434361616262616164646161626261619d9c6161626261619b9a4343434343434343505150525051505450515052505150995051505250515098434343434343434397969594939291908f8e8d8c8b8a89888786858483828180,
  0xc232ba1908609950c85c286cae086434d657432105d2bb02190bf99d50c84172eca28640fb657432105cbb2921883ed95d0c4816eace08642f3567430215cbb29a1083ed95d084c16eace08462f3567420315bab3820993cd59d040c95aace086436d564703215cbb2a19083ed95cc85016eace06482f3567320415bab3818a13cd59cc41095aace068436d563704215bab3810a1bcd59c8410d5aace048636d5627043156ab380a195b5585c10ca4cac0e8643816543217051515252515153535151525251515454515152525151535351515252515160a360616062606160636061606260616064606160626061606360616062606160a2515152525151535351515252515154545151525251515353515152525151a1a09f9e9d9c9b9a999897969594939291908f8e8d8c8b8a89888786858483828180,
  0x3a193a8b022811589c40ce884ea2c06a035627104c733aa189014d590dc804806aec42087061452730861238a831a05591cc804808aec420670613527408611b8a83220558dd080608ace8602586765432100310ba18328f1590dc804c40a84ce62c65462370131029933a0b194d891c0606cea8624050564320713a1ab930822810855d80cc4cea86420c624153706862a3b1009a0504959c0c4aeca6842116452610733a22b93081a80c855d810c4cea68420c6231547068629bb100a204c4959c104aeca864211635261074c70b921b2814c850dd41a062e486ca05021435076032b3a18090f0850dd4180acea8624115452617034343434343434343515152525151afae515152525151adac515152525151abaa434343434343434362626262a9a8a7a662626262a5a4a3a262626262a1a09f9e43434343434343435151525251519d9c5151525251519b9a5151525251519998434343434343434397969594939291908f8e8d8c8b8a89888786858483828180,
  0x2b594d1c8424cca86e42154465210734f2b1ba10832958d1c8411cca6e84211a654372103db3aa19081e99d50c840f4cea8640279675432103d33aa18811e59d50c480f2cea8604353465210732633aa190812d9d50c84096cea86402496754321025b3aa18811259d50c48092cea8604288356210471b3b2a19080a959cd084054ace684039725643107152b39a08165c5590c81f2e0ac8642ed65634210743434343434343435051505250515054505150525051509e505150525051509d4343434343434343606160626061609c606160626061609b606160626061609a4343434343434343505150525051505450515052505150995051505250515098434343434343434397969594939291908f8e8d8c8b8a89888786858483828180,
  0x14d651743209d2b3882195319450c9c274cae028654c560432715cb3a8a1902e19d450c8170aec08642f8657432105a3b2921882d995c50c816cace08642f2657431205a3b29a1082d995c508c16cace08462f2657421305432b8a0192b195c50c8158ace086436c654713205a3b2a19082d995c4c9016cace06482f2657321405432b898212b195c4d08158ace068436c653714205432b89021ab195c490c158ace048636c652714304f32b8821932959c410c994cae028654b6514327051515252515153535151525251515454515152525151535351515252515160a46062606260636063606260626064606460626062606360636062606260a360a2515152525151535351515252515154545151525251515353515152525151a1a09f9e9d9c9b9a999897969594939291908f8e8d8c8b8a89888786858483828180,
  0x731b2b908231194d085c0eca8ec0642d7475602136ba3ab0091a1158dd0085b08eac04270c24615073860a312839b0d94d085c1cc08ae426cc44506217396b3a9a1082094d901c8504a08c6e4319564307213b2b3a1810b619d50c841aecea864210c264153706bb3aa189043059094dc108a80ec642c34506217321ab39a0109a19d4d0840cecea68420264750621333b3a9a0900991d41848ccceca864207d563470213423a8310989d9d4d08404ccea6842025675342101333a9a0900959d4d0480faa80ce64316564307214343434343434343515152525151606451515252515160a751515252515160a64343434343434343606460646064606460a560a460a360a260a160a0609f609e43434343434343435151525251519d9c5151525251519b9a5151525251519998434343434343434397969594939291908f8e8d8c8b8a89888786858483828180,
  0x14aac68e0431a56430721432b1ba010c61590dc08716aec8604320564370212b9ab0390a26558d1c084826ac0e428c9653472103babb21810b759d50c841b8cea8642078576432016e33aa18901e15d90c408ecaec860431256473021232bb218109295d90c8408aaec86042485764320122abb218091215d90c40886aec8604285365210471533a9a1080a59d4d084050cea6842074356271041433a9a0901d0d585c813148ca0e426d5653421704343434343434343515152525151606451515252515160a151515252515160a043434343434343436061606260616064606160626061609f606160626061609e43434343434343435151525251519d9c5151525251519b9a5151525251519998434343434343434397969594939291908f8e8d8c8b8a89888786858483828180,
  0x7db2a399083cd590c81c564ac8e6402f1564327012f2a303990ad9951cc8408c8cae0264f265432710603b2a19083455185cc8096a8c0e642b14651320719bb2a19083884c9811d460eca86420df1326074510bb2a118838484d81d503ceca84620e35463720110bb2a1908384c4981d503ceca86420e3546273010bbb2a19083759505cc8054ca8e0642b0465132074242424243434343424242425151609b5151525251515353515152525151609a42424242434343434242424260616099606160626061606360616062606160984242424243434343424242425151979651515252515153535151525251519594424242424343434342424242939291908f8e8d8c8b8a89888786858483828180,
  0x2e15905cc816cac8264e0d26547032176b229903892d159c0c8562ac8264e0b6546132702eb22b89902cd5904c9c096ca8e0642b15461327018bb2a19081ec4c941d905eeca864207713250764103b2a11881e848d4191c2e0642c8aedd32150647103b2a19081e84c94191c2e0462c8aedd231506470b3b2a1908055d950c84026eca86420af564132704141424241414343414142424141509a5052505250535053505250525061509941414242414143434141424241419897616162626161636361616262616196954141424241414343414142424141509450525052505350535052505250935092414142424141434341414242414191908f8e8d8c8b8a89888786858483828180,
  0x1f0ca8e6420f26543217068a2b389902c5591cc804948ace2640f05643270168a32b8190ac5951cc840948cae0642f0654327105f3b2a19082f5d590c8057aeca86420ec654327101833aa19081dc4c9811d4ee064a28ec75132607450fbb2a1188370c85815d1b8640a2ce8c2213605740fbb2a19083708c5815d1b8460a2ce8c2312605740a3b2a19081919505cc80c8ac80e642ee654321704242424243434343424242425151609d5151525251515353515152525151609c424242424343434342424242609b609a606260626063606360626062609960984242424243434343424242425151979651515252515153535151525251519594424242424343434342424242939291908f8e8d8c8b8a89888786858483828180,
  0x6f9b2b810a3d194dd0840ea6cae042972654372103ca9b38210a48d94851c32e8cae042771654321073cb1ab8210a48d58851c32e8ace042771564321077232ba19083dd085d940dba842e0ca6b0142765306ea0938329ac0905d94c0528420eca762654732102eb2b9a10825dd950c8412ceca8624073421736504b3b2a19081cd049cd94128eca864208f365214070a9b3a90a02bd085d940cc8842e0ca6ee421657033220938329bb904995c0f1ec8ae0427706543217043434343434343435151525251515454515152525151a3a2515152525151a1a0434343434343434361616262616164646161626261619f9e6161626261619d9c434343434343434351515252515154545151525251519b9a5151525251519998434343434343434397969594939291908f8e8d8c8b8a89888786858483828180,
  0x668a3299384811944c1c89426c48ea044136247502409b12283c751944dc099a08ac46e32045602173250129a3b0910094d1d849004a68c2f1d45602713993b2a190853d519c480e9ec8ae06251f46513027883b2a190843dd5908c061eeca864215b63251740853ab211809b98c509d4212eac846035954637201853b2a1908425d950c840dca4086ec3596452731083bb2a19081c4d84915c0e24a068ce31e465130274242424243434343424242425151606551515353515153535151606251516065424242424343434342424242609f609e60626062609d609c60626062609b609a4242424243434343424242425151999851515353515153535151979651519594424242424343434342424242939291908f8e8d8c8b8a89888786858483828180,
  0x58ab213980a915908c1c5a08ace260490564723012422b389812855908dc06aeeca86420e94653170287b3aa1908568c9581c50dcac80e462e64653710285323a89812edd950c840e4c8ae06249f564237010f2bb21180b70c8581d50546402aec99763251740163b2a19081d848d811d4506402ace874123604750e3b2a1908368c8581d50c6460a2ce99036215740093b2a190835c8c5815d0c2ac80e462a0564230714242424243434343424242425151609f5151535351515353515160625151609e424242424343434342424242609d609c606260626063606360626062609b609a4242424243434343424242425151999851515353515153535151979651519594424242424343434342424242939291908f8e8d8c8b8a89888786858483828180,
  0x542a30b8192695904c9c1348ca064e2be65473210c3bb2a118861dd950c84100a8c2e0649e546107322bb22b899026515805cc8aeca8e064299546107321009812ba30599d50c8402cce8a6402146547321007bb2a1188071519c4c08388ace0624da5463710207bb2a1908071519c480c388ace0426da5462710306bb2a190854055018c9ea008a2c64e8a654321074141424241414343414142424141509b5052505250535053505250525061509a41414242414143434141424241416099606160986061609760616096606160954141424241414343414142424141509450525052505350535052505250935092414142424141434341414242414191908f8e8d8c8b8a89888786858483828180,
  0x1c2a8ce0462b5564273106e32a38190a49195c4c81b8c8ae062492564723101432a03990a8d5908dc403ae642ca80a76547321087b2ba1180af1d914c480c6ca8e0642aa5642310787b23a89812f1d950c840c6c8ae0624aa4651320770909b82b22d48c55d901b8642e0ca892132746506e18938322a488c5d5900506420eca8a3231567400ebb2a190829cc85d9500c6642e0ca8aa231564073198938322aa84c91941c12ca8e0642a9564231704242424243434343424242425151a1a051515353515153535151626251519f9e42424242434343434242424261619d9c61616262616163636161626261619b9a4242424243434343424242425151999851515353515153535151979651519594424242424343434342424242939291908f8e8d8c8b8a89888786858483828180,
  0x880ac684e3416543720122023129b8d059149cc04800ac6842f3f6543207166a33a90982f09d18c542b46ace04292153612740a7ab39a081331d9148c421aa6c0e249376543720166ab3a18902f0dd588502b448ce062b2142613750a7a3392881b31d950c8421a84c0e26b37645273016832b9a1009ccc8551d80b8eca864205b765432105d93a318a81b519c944c0e28ce4a6031e563741205d9bab10a01b559cd0480e2ace684031e4627513033ab39a0811c0c85519c208a6ce02493e65432701434343434343434352525252545454545252525261616363525252526161a5a44343434343434343616162626161a3a26161626261616363616162626161a1a043434343434343435252525254545454525252529f9e9d9c525252529b9a9998434343434343434397969594939291908f8e8d8c8b8a89888786858483828180,
  0x6a64ec2a08e7654732011aa13b0a81b9d94dd0806064ce860a23c654327011aa9bb0a0139d909d4c06066cea40823c645237011aaa3b098139d8c9d5006068cea40623c6352470181ab3a18108f1890d5c040a2ae860c438654320711ab1ba9200b9d505d8c0a066aec20843c546137021ab23a9180b9d4c5d900a068aec20643c5361470281b2ba18090f1450d9c080a4ce860a238564310721ab2ba1900b9d085d940e06a8ec20463c4261570381b23a90098f105499c0c0a6cea408238465210731ab2b9a100b9cc85d941206a6ec20483c3261570481b1ba900a0f0c5499c100a8cea4062383652107481b13a180a8f0850d9c140aace86042382643107502b2ba18090e0550c81d808eca8642037654327014343434343434343525252526161b5b4525252526161b3b2525252526161b1b043434343434343436161afae6161adac6161abaa6161a9a86161a7a66161a5a4434343434343434352525252a3a2a1a0525252529f9e9d9c525252529b9a9998434343434343434397969594939291908f8e8d8c8b8a89888786858483828180,
  0x6129bb0a013b9909d4c072aeca864216a64523701220ab9a13016c990dd442b2c8ea46031e36524170c82b39a010a81189d440cc42ae86c0565645230716f323a9180a8cd459c900e826ae084cd5531674023a18ab831235544d1d8086a62ae0c48d353164072221ab8b12016c9185d4c320a8e2c046a064275301aca33a9081c78550dc980c46aec280565465210732b32392980b319d148c421aa6e2c04870426735108e3b2a19082714c5d900a186ca0e482c65316740286a8b9a0131c1891c54c048a6e2c048e764257301860a283931b1944d1d80a066cae04836464523701434343434343434352525252545454545252525261616565525252526161656543434343434343436161abaa6161a9a86161a7a66161a5a46161a3a26161a1a043434343434343435252525254545454525252529f9e9d9c525252529b9a9998434343434343434397969594939291908f8e8d8c8b8a89888786858483828180,
  0x3b1951cc840b8ca84e6209f465731022e3228b99027d591cc80612ace84620714657231038ab2389903a1950c85c0b8a8c0e6429f6547321084b2ba11809c5159c8c04e2ca8e0642e85643207184b23a89811c5519c4c08e2c8ae0624e84653107216bb2a19080a0c8419d50506402aec98a6325174014188123b2e298c509d4314a6084ec235213605740d3b2a19081808c5815d0c0460a2ce82431206745300982133a890c8419d50486402aec8e765432170424242424343434342424242515160a25151535351515353515160a1515160a0424242424343434342424242609f609e6063606360636063609d609c609b609a4242424243434343424242425151999851515353515153535151979651519594424242424343434342424242939291908f8e8d8c8b8a89888786858483828180,
  0x67923b1a8816c9d0d9440b64e86ca034065437210679abb120816cdd499040b66ea4c803406452731096ab39a0811c0c9d51840e064ea8c033e6543210767a33a918816d1d894c40b68ec4a603405362741096b2ba18811c109d8d440e084ec6a033e5634210767ab3a190816d5d8d0840b6aec68403404263751096b23a90819c14dd89040e0a6ec48033e4625310767b2b9a10816d9d50c840b6cea86403403254761096a9bb10821c191d48c40e0c8ea46033e3526410796a13b18829c195d0c840e0cae864033e243651073332ba18816198d5c50830cc6ae08433d6543271043434343434343435252525254545454525252526363636352525252abaaa9a8434343434343434362626262a7a6a5a4626262626363636362626262a3a2a1a043434343434343435252525254545454525252529f9e9d9c525252529b9a9998434343434343434397969594939291908f8e8d8c8b8a89888786858483828180,
  0x2995909cc0532ac8460e299465130722b2a339900a75950c85c30e0ca86e4280546201738533aa190853c958d041cd8ca8e06427f465173028533a2989053c518d481cd8c8ae06247f564273010f990833aa0759d50c84038cea8642150632517400e33a298905418c509d4034cea864211c653427100a19083b2a36884d8151c24ac8e4062d94652713009232b88193655905c8c0c0ac80e4629c654321704242424243434343424242425151609e5151535351515353515160625151609d4242424243434343424242426061609c606160626061609b606160626061609a4242424243434343424242425151999851515353515153535151979651519594424242424343434342424242939291908f8e8d8c8b8a89888786858483828180,
  0x168ca84e620a8654231705432291838969519c84c14cac8264e0a8546130722d322b89182999508c5c0b4ca8e0462a664523071173b2a19080819d508c4040ce8a46021f65472310102ba3098107d591c4c803e8cae06422b765432100dbb2a190803d1d940c841eaec826401d2310654707b3aa11880744c81591c3a06428caea765423107414142424141434341414242414150995052505250535053505250525061509841414242414143434141424241416097606160636061606360616096606160954141424241414343414142424141509450525052505350535052505250935092414142424141434341414242414191908f8e8d8c8b8a89888786858483828180,
  0x71a9bb0a012c0990dd4418484ce0a2771645273013c21338289a8d189d44c0e808ca462f6f6452307171b23a9180ac054d1d8818462ae0c4971536174023c18ab831228cd45d8900e806ac284f6f536140722c9ab8b1202f054dd09824eeac68240aa64275301ad233a908196cd5c59083208ac0e2656a645273012ca33928982f0991cc542b46aec24085b4672531093bb2a19082a94c5d900b206ca0e4836a536174028dbb2a19081b49905cd41ae6aec2408a0264351076ba33a9081a8054d1881f1c6cae04836e64523701434343434343434352525252545454545252525261616363525252526161656543434343434343436161a7a66161a5a461616363616163636161a3a26161a1a043434343434343435252525254545454525252529f9e9d9c525252529b9a9998434343434343434397969594939291908f8e8d8c8b8a89888786858483828180,
  0xac5634721065329a0390b2cd59c08511aac6e8420413567021464b29a010bc89590dc84132ca6e8042c5653470213d2b3a1908054dd5885003a8420aec727564723100ea0902bb1c9d591c4c82a08ac0e427145647321025ab39a1082f51d58840cdeeca86240bb4576213037bb2a19082ed15d848c0d2eca864204f65374021099bb2908219159d0c840c6ace86403906253401731ab3a1881641854d009e9c8ac0e426c8653402174343434343434343505150525051506450515052505150a0505150525051509f434343434343434361616262616164646161626261619e9d6161626261619c9b4343434343434343505150525051509a50515052505150995051505250515098434343434343434397969594939291908f8e8d8c8b8a89888786858483828180,
  0x71232b80993e9951cc840ee8cae0264f4654327103d2a338190ad5591cc84054ca80e642b0465132703d322b8190ad5951cc84054ac80e642b0456132705fbb2a190825d1945cc80260c8a642eaf465132077109938232be8c85d9500ee264e08caf4321657403d109b832a2d48c5d9500546420eca8b0132465703d1893832a2d4c85d9500544620eca8b01234657009818932a3abc4c91941c14ca8e0642ae4651327042424242434343434242424251519f9e51515252515153535151525251519d9c42424242434343434242424261619b9a616162626161636361616262616199984242424243434343424242425151979651515252515153535151525251519594424242424343434342424242939291908f8e8d8c8b8a89888786858483828180,
  0x1515467103259b1923a882ad8c915c4156c468ae213b46532710ba3b2a19081e505581cc8f280ac2e655364573210afbb2a19081d905581cc8ec80ac2e65124561073206993b082a541915c4c82a0c8ae06431445610327873b2a19082598c9c51412cc64e08a29163274510843b2a11881b98c9c5140dcc64e08a2e623651074843b2a19081b988dc5140dcc46e08a2e632651074833b2a190836055180c9db00a8c264f13456103274242424243434343424242426061606552525252535353535252525260616065424242424343434342424242606160a06061609f6061609e6061609d6061609c4242424243434343424242429b9a999852525252535353535252525297969594424242424343434342424242939291908f8e8d8c8b8a89888786858483828180,
  0x245950c9c40f88ace20647c5467103248b192a3881f08d9c4150f864ce20a88965432710afaa3b0819251951c4c8128ca8e064287654732108333aa19081a1951c4c80d0ca8e064284654327108333a299081a1915c4c80d0c8ae06428464532710af993b082a2518c9c550128c64e0a8287632754108333992a081a18c9c5500d0c64e0a828463254710833391aa081a188dc5500d0c46e0a828462354710063b2a190809d951c4c804eca8e06428365432710424242424343434342424242606160a2525252525353535352525252606160a1424242424343434342424242606160a06061609f6061609e6061609d6061609c4242424243434343424242429b9a999852525252535353535252525297969594424242424343434342424242939291908f8e8d8c8b8a89888786858483828180,
  0x24d950c9c411aca864e2080546701324b31928a3846d94d09c4236ca486e207c4561703224a028b399221951cc840868cae02648565432710842a3b00994a905580c9cd2c8ae06424f546017320bb3aa190804c0c49d51828cea864209463251740083b2a118818cc498151c24cae86402d745637102083b2a190818c84d8151c24cae84602d7456271038322883b193619505cc80d00a82c64e8b654321704242424243434343424242425151609e5151525251515353515152525151609d4242424243434343424242426061609c6061609b6061609a60616099606160984242424243434343424242425151979651515252515153535151525251519594424242424343434342424242939291908f8e8d8c8b8a89888786858483828180,
  0x1d28cae26047f465713025d9b0a392813d1944c1c8dcc6284ae10d3261507435ab238918209914c49c1764a08e6c24f456021733729021b38c348d4185d0d6ca8e0642825462037183b3a2989019d519c480ccec8ae06247e645317201619083b2a18cc8581d50c6460a2ec94e632517400933a298901a18c509d40c0460a2ec90c25306741092ba31018980c8581d50d0a4086ec30c36215740073b2a1908099519c480c4cc8ae06248164531270424242424343434342424242515160a1515153535151535351516062515160a0424242424343434342424242609f609e60626062609d609c60626062609b609a4242424243434343424242425151999851515353515153535151979651519594424242424343434342424242939291908f8e8d8c8b8a89888786858483828180,
  0x840ca8642f4265437210c5aa338190cf1951cc840820ac6842f4165432107c5b1ab8210cf158dd0840820ca8642f415634210768ab3a190825d9d50c842ae8cea4206bc35762140aba33a8901af0d5d8490254c8ae0427216547321068b2b9a10825d5d8d0842ae6aec4208bc46752130ab9abb09022f119d448c254a6ce042921563742105ea33a90819cd95d0c840e4cae864025b124365703932ba188116c850d95c20ac8ae04274065432170434343434343434351515252515154545151525251516363515152525151a1a043434343434343436161626261619f9e61616262616163636161626261619d9c434343434343434351515252515154545151525251519b9a5151525251519998434343434343434397969594939291908f8e8d8c8b8a89888786858483828180,
  0x155654327102e9930aba01648d855d00b264c2ae8151456170322c0228b193d51951cc840ae08a2c64f22546013278722883b1962d45181cc9960a8c264f20546017326033aa19082fd9d50c8417ccea86420966325174032bb2a118843d519c4c0a14a8ce06255a4563710232bb2a190843d519c480e14a8ce04275a45627103842a33809956d9505cc8254ac80e6432154601327424242424343434342424242515160645151525251515353515152525151609c424242424343434342424242606160646061609b6061609a60616099606160984242424243434343424242425151979651515252515153535151525251519594424242424343434342424242939291908f8e8d8c8b8a89888786858483828180,
  0x7cb193aa083c4d895041de24c6a820eef36254710bd3b2a190837c55180c9dbe0a8c264f9865473210ba33aa190838105581cc9c080ac2e656354610327ba33a2990838145181cc9c0a08c2e656345610327973b2a1908174c985d500ba64c0ea82b3632754108733992a081288d85d5009446c0ea82f036254107873391aa08128c985d5009464c0ea82f026354107afaa3388190a58c9c550052c64e0a8362546103274242424243434343424242426061606452525252535353535252525260616065424242424343434342424242606160646061609f6061609e6061609d6061609c4242424243434343424242429b9a999852525252535353535252525297969594424242424343434342424242939291908f8e8d8c8b8a89888786858483828180,
  0x15832a3990a9d950dc841b4ca8e06428a465713206d322b8189229591c8c4212aec84620cc56437210302b238118a71950c841db4a8ce04268a6547321084b3aa19083319509cc40c0ca8e06429c5642310784b3a298903319145cc80c0c8ae06249c46513207158190bb2a29cc859d501b4642e0ca88a132746506d18938322a288c5d5900c0462e0ac89c321654076d109b82a3228c85d9500c0642e0ca89c231564073018938322a704c91941c10ca8e06429b654321704242424243434343424242425151a3a25151535351515353515162625151a1a042424242434343434242424261619f9e6161626261619d9c6161626261619b9a4242424243434343424242425151999851515353515153535151979651519594424242424343434342424242939291908f8e8d8c8b8a89888786858483828180,
  0xb6654273105632a11b88299591cc804b28ace4260ab6542317067232b809924d951c8c408a8cae0264a46542371032b3aa118855c5194c81cdec8ae0462e95643720110b3aa11881e884d81d503ecea8462079213605740b91883b2a370c498151c58cae86402782136057407aa3b009907595d08c4038cae8460327652437100833aa118836d9505c8c0c6ac80e642aa654231704242424243434343424242425151609c5151525251515353515152525151609b4242424243434343424242426061609a606160636061606360616099606160984242424243434343424242425151979651515252515153535151525251519594424242424343434342424242939291908f8e8d8c8b8a89888786858483828180,
  0xea6547321075329ba108155950dc841108ca420e688365210741fab21b908221158841cd106ac420e83f654372101b32ba190804cd9d48410266cea40289446527103099b3a88122511945c80d288ca0e42687465210731b32b9a10804d19d4840c268cea4026943652710409a33a8811a50d945c811286ca0e428873652107405bb2a190802995d0c84014cae864038f625431070532ba188163d8550c81f1ec0a8642e5465432107434343434343434350515052505150a0505150525051509f505150525051509e4343434343434343606160626061609d606160626061609c606160626061609b4343434343434343505150525051509a50515052505150995051505250515098434343434343434397969594939291908f8e8d8c8b8a89888786858483828180,
  0xb9564173205bab2099382dd1940c9c564ac8264e0b4654732102f322b89902d95904c81cbcca8e0642b646503217193b2a19080c59d50c84062ce8a640230564732101733aa1908085591c4c80428cae0642e1546371201733aa1188085591c48c0428cae0462e1546271301009812b239e95185cc80f48ac0e642b556413207414142424141434341414242414150985052505250535053505250525061509741414242414143434141424241416096606160626061606360616062606160954141424241414343414142424141509450525052505350535052505250935092414142424141434341414242414191908f8e8d8c8b8a89888786858483828180,
  0x1e4ca6e82416c65431720669ab3892029158dd0084886ace24816b65431270669b2b8120a9194dd0480886cae04836b5643027170b2ba189037508581d4dba840a2ec6c221460537159bb2a1081e0491814dcf0048a2c6f61654731202d32b9a09055d1d94840eae8eac40265c65734210c39bb292082ec58d509c1760a6c84e29f365241070ea1083b29b6d95d0c481b6ace8604395645271306d32ba1881641519c408f20c8ae02476a654312704343434343434343515152525151545451515252515160a151515252515160a04343434343434343606260626064606460626062609f609e60626062609d609c434343434343434351515252515154545151525251519b9a5151525251519998434343434343434397969594939291908f8e8d8c8b8a89888786858483828180,
  0xab5634721062b29a083932d15d8840e36aec864211b576432013e1b29083a4a959d0c40a1ac2a6804f0d6053412762329a0813ce15188dc413aac68e42125564327103cab3a190849d5d188c424eae8c46031442510763a822b93081c715d188c4238ae8c4603355462731024ab39a1082ecd59c8501766ace40832d4257310634b3a9a0811ad15c984c0d68ae4c06282563472104a23a93081b5c491418ddae048a2c6f11425107633422b93081c31854d009e18c0a6824f24564327104343434343434343505150525051506450515052505150a450515052505150a34343434343434343626262626464646462626262a2a1a09f626262629e9d9c9b4343434343434343505150525051509a50515052505150995051505250515098434343434343434397969594939291908f8e8d8c8b8a89888786858483828180,
  0x164ac84e602a55642307152a32898392895908dc04b4a8c0e462a6564237018833aa19083351589c4c08a8ac0e264a4564230178833a298903355185c8c08aa8c0e462a4465130271811883b2a38484d815d03cace84602e0213605740f233a898138048d811d45acea86420de546372010f99083b2a0ac0c859d50586420cea8785462730116189033a29e11585cc0850ca8e0642a3564230174242424243434343424242425151609d5151535351515353515160625151609c4242424243434343424242426061609b6061606260616063606160626061609a4242424243434343424242425151999851515353515153535151979651519594424242424343434342424242939291908f8e8d8c8b8a89888786858483828180,
  0x139654317202c8a3129b848991449cc0ac82c4ae0738654312702c81a93238c894d809d04ac60a4ce293856340271672b3a1810a599d50c482ae8cae40275a24651307c39b3a8a1046d951c4c829e8ca0e4271f654731206732b9a09055cd59c84112caec680435a23560417c3a2bb0190d3cd585c81236ac6e08431f5637402137b2ba18901b995d0c480dcace6804359246513073632ba18814354d9c40921ac8ae0247376543127043434343434343435151525251515454515152525151606351515252515160a0434343434343434360626062609f609e606260626063606360626062609d609c434343434343434351515252515154545151525251519b9a5151525251519998434343434343434397969594939291908f8e8d8c8b8a89888786858483828180,
  0x3fd951cc841748cae6420ba564732107f32a19083ae9951cc841fcac86420efe465321071a3b2a1908089d9500c8444eca826401976541032113b2a1188065d95080c432eca84260e565437210113b2a1908065d950c08432eca86240e5654273100cbb2a19083959505cc81caca80e642fd65432107404140424041404340414042404140965051505250515053505150525051509540414042404140434041404240414094606160626061606360616062606160934041404240414043404140424041409250515052505150535051505250515091404140424041404340414042404140908f8e8d8c8b8a89888786858483828180,
  0xd2564327106723299388339590c9c4180c602a8e50e361054725f3180aa39259950c805da4a482ce609565432701672128b398341194c85c19ca482ce60d05643217026018b13aa1180c589d50960264ca8e4a01326547601081aa3b43848c151d97c4206a8ec962541603725818b12a39280c58951d7ac602a8e47331062547323232324041404340414062404140983232323250515053505150625051509732323232404140434041406240414096323232326161959461616262616193923232323240414043404140914041409032323232505150535051508f5051508e32323232404140434041408d4041408c323232328b8a89888786858483828180,
  0x1694d8509c0ae6ac28e0589546237102ba9b0a3901594d8509c17cca62e841871653742026bb1a28094c99508dc4214a2c6480f4f465230712d1020b2b995c09059cd4ae4082cea6562041657326bb2a1908428c594109e64c860ea434f463052715f2100bb29c28850158df0e2840eca74f642503718500a11b2bc25458c901e9ec8064ae2cc5634120732323232414143434141505441415054323232325061509a506150625061509932323232414143434141606241416098323232326061609760616062606160963232323241414343414150544141505432323232509550945093509250915090323232324141434341418f8e41418d8c323232328b8a89888786858483828180,
  0x261950c9c40bca8c4620e5e456231079731aa08391755188c41c22e620c4a8d2564321076012a3081bb45194c841d8048ac206ed1564321074c188313aa17840c9951cbc0264ca8e5d1032654708bb2a1908300840d519d804026a8cebf2546103769098312a3b440c58951da2260c4a8e9765432107323232324041404340414062404140963232323250515053505150625051509532323232404140434041406240414094323232326061609360616062606160923232323240414043404140914041409032323232505150535051508f5051508e32323232404140434041408d4041408c323232328b8a89888786858483828180,
  0x1fcca8e6420fb654321707db22990b83e5950c85c130ca8e0642b86547321026232b8190be1950c85c098ac8e0642f8645321700c8190aa3b394c8581d5062cae86420e21326075418b2ba18903888c581d5030eca84260e45463721018b2ba1098388c8581d5030eca86240e4546273100c3b2a19083915185cc806ca8c0e642f765432170414142424141434341414242414160995151525251515353515152525151609841414242414143434141424241416097606160626061606360616062606160964141424241414343414142424141959451515252515153535151525251519392414142424141434341414242414191908f8e8d8c8b8a89888786858483828180,
  0xed5467302149b2a109b824d91484dc17eca8e426096654271304b32a0b91824595084dc12aca8e0426ea5463072124a32b8190a4195084dc092ac8e064290645213700c33aa10980d884d81d502e0642a8ec2a321065470b81892a3b0a8c481951ebea860ec4229321065470b32ba109804c08c551d8280642a8ec64231605470a01892a3b1904c98151d280a86c42e8f654213704141424241414343414142424141609c5151525251515353515152525151609b4141424241414343414142424141609a606360636063606360996098609760964141424241414343414142424141959451515252515153535151525251519392414142424141434341414242414191908f8e8d8c8b8a89888786858483828180,
  0x6f654321703632a190839bd0d9449c0d2ac846e026f6134057234a1b28b901b184d0149cd6ac84602e6f4256037134b2a193881bd409059ccd284ac0e626c5024163735b2a190839b10d94481cd884ac062e6b3461502737980b123a9a584d01d48d8602c48ae6b436512073790829a3b1b08414d19cd2a0482ec66b4256031734980b13a29ad84d0149cd6a0482c6e6a654321073232323240414053404140624041409c3232323251515353515160625151609b323232324041409a404140624041409932323232609860976062606260966095323232324041405340414094404140933232323251515353515192915151908f323232324041408e4041408d4041408c323232328b8a89888786858483828180,
  0x72463517203923128b98415158c9c04e4c2680e4a6746351720393092039a99d18945cc20ac8264ea1044563270139229b03909c914981cc60a8ca64e20725034172633a29b03909c940905cd8ce8a4c0e630554032761822329938819d90c55c80cec842ae61046143270539081b2b9219c04d59c90ce206cae4866643157203908132b9a19c04959cd0ce204cae686664215730828b0193a2c10144c9d1a082c064e8b8665432107323232324041406540414065404140653232323251516065515160655151606532323232404140a04041409f4041409e32323232609d609c609b609a60996098323232324041409740414096404140953232323251519493515192915151908f323232324041408e4041408d4041408c323232328b8a89888786858483828180,
  0x1caca8e0642fd654732103da32b8190be9950c85c0f6ac8e0642fa645321701b2a338190bdd950c841cf6ca8e0642fa546321701b322b8190bdd590c841c6cca8e0642f74653210772990b832a3f4c85d9500f6264e0ca8fa321654703d918b832a3e8c49951c06c426e0ca8f7321654073d990b832a3e884d951c06c624e0ca8f7231654071b190b832a3dc4c99501c16ca8e0642f66543217041414242414143434141424241419d9c51515252515153535151525251519b9a41414242414143434141424241419998616162626161636361616262616197964141424241414343414142424141959451515252515153535151525251519392414142424141434341414242414191908f8e8d8c8b8a89888786858483828180,
  0x1f8ca8e6420f5654327105bab2399083cd590c9c416eca8e6420f3654327100899083a32b499145cc81a4c8a0e642ed654327100ca3b288190cd95d0c84066cae864037a6532741018989032ba0c08c4195d0604602cae8df4653710218909832ba0c0c84195d0606402cae8df4652710317989032ba1dd1945c0c8ee8ca0e264f465432107424242424343434342424242505150995051505250515053505150525051509842424242434343434242424260616097606160626061606360616062606160964242424243434343424242425051509550515052505150535051505250515094424242424343434342424242939291908f8e8d8c8b8a89888786858483828180,
  0x689b2a0b90334d9505c82208c40ae638b62450371269a8b381255d194c9c061484c0ea275a246501736898a933a0340d950481d9a62a4ce80cf3654127023021309ba90810985cd48a0482c6ae440241635726a3b12818d5c854d1c189ceca864205c536142708812083ab1e2c50940dd88a084c26ae44042613578512083ab1d69085419cce4840c2ae65b3561420732323232414143434141505241415054323232325061509b505250525061509a32323232414143434141626241419998323232326161979661616262616195943232323241414343414150524141505432323232509350925052505250915090323232324141434341418f8e41418d8c323232328b8a89888786858483828180,
  0x338d95041c9966ca82e04ce264501736593228389e1c594c91c30e0c846ae31b654321072598a833a1124c54191c88a62a0ce844831506472259020b3a9924810595cc8a4082cea64820416573329a8833a11bd44d81d0a146a02c8e4bb03154267329200b3a9c28904195ccde804c2ea6bb12045367840829923b1b854c1891cdc0842c6ae6d1530624732323232414143434141505241415054323232325061509a505250525061509932323232414143434141609841416097323232326061609660616095606160943232323241414343414150524141505432323232509350925052505250915090323232324141434341418f8e41418d8c323232328b8a89888786858483828180,
  0x5d23283990bf1950c85c172ac8e6420fb654321075cb2a399083ed590c841d308ca0e642b8465032171123b281908640c85d19464cae8642033654732101932ba18900cd951cc480626402ca8ee2465370211932ba10980cd951c84c0624602ca8ee24652703118898132a3b891945c0c8f68ca0e642fa65432107414142424141434341414242414150975051505250515053505150525051509641414242414143434141424241416095606160626061606360616062606160944141424241414343414142424141509350515052505150535051505250515092414142424141434341414242414191908f8e8d8c8b8a89888786858483828180,
  0x18d456327012f21302b9896091815c4cb484c0ae6259246051372f18a833a11604d419c90b462a0ce8459135062476032103a98b38991404de208c04a6e2cd264501376029883b2133854d8091e206a02c8e4cd1536024723bb2a190813519c940c4ca8c40ea635756243170329a883b2155d944d09c21e8c04a6e2bc04263157323232324141434341415052414150543232323250615063505250525061509832323232414143434141609741416096323232326061606360616095606160943232323241414343414150524141505432323232509350925052505250915090323232324141434341418f8e41418d8c323232328b8a89888786858483828180,
  0x559590c9c42ac8ca20e6552564327109732ba1908635158dc40b1a8ac4e207555643210797323a88196355185cc831aa8c0e64355465103270899082a3b30159d0c84180ace864030e6547321060233a8819441951cc48220ca8e60438b5463721060233a8811c41951c84c220ca8e40638b5462731087322b881962d1585c0cb168ac0e2653c65432107424242424343434342424242505150545051506250515063505150625051509a42424242434343434242424260616099606160626061606360616062606160984242424243434343424242425051505450515097505150965051509550515094424242424343434342424242939291908f8e8d8c8b8a89888786858483828180,
  0x2dd5909cc415aac846e20eb6543721052ab211b882a1951cc840b08cae4206ac5642310760232b88193395185c8c19ca8c0e46293465103271898903b2a08559d08c4042ace8460374653274100c233a8819079195c4c083c8cae0624e0546372101018903b2a07c8c4159d03e4602ace879546273100ba32b88193719505cc81b8ca80e64292465103274242424243434343424242425051509a5051505350515053505150625051509942424242434343434242424260616098606160626061606360616062606160974242424243434343424242425051509650515053505150535051509550515094424242424343434342424242939291908f8e8d8c8b8a89888786858483828180,
  0xeb65473210472b21938823919441cc90cac864e209a654732108732ba190832d158dc409968ac4e2068d5643210787323a881932d5185cc8196a8c0e6428d465103271798903b2a05d59d0c8402eace864035f326510740ba33a88190b0c481951c586042ca8e76546372100ba33a88118b084c1951c584062ca8e7654627310af8832193a9d91585c0c8ec8ac0e2648c564321074242424243434343424242425051509c5051506250515063505150625051509b4242424243434343424242426061609a606160626061606360616062606160994242424243434343424242425051509850515097505150965051509550515094424242424343434342424242939291908f8e8d8c8b8a89888786858483828180,
  0x8a48ca20e641246517032290b022b990c919441cc8242c08ea64024651073abb21ab8904291588dc06548ca64e20bd453076215d8982b3a11390d5c18860e8ca4e6207250341627388298a313d3d90c55c80d8c842ae610d61423705abb0983a12d3d84d01c957686a0ce252d463517208508311baa1b184901cd60e4c028ae66746251370950b0193a2c359048dd40e2a0682c4e7050341627323232324041406340414065404140653232323251516063515160655151606532323232404140634041409d4041409c3232323260636063609b609a60996098323232324041409740414096404140953232323251519493515192915151908f323232324041408e4041408d4041408c323232328b8a89888786858483828180
]

def CVerify8 (i : ℕ) : Bool := scan (octChecked 7 cr7 cr8 cj8 i) 0 (2^7)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
lemma cchecked7 : scan CVerify7 0 cr6.size = true := by
  have cblock7_0 : scan CVerify7 0 1 = true := by decide +kernel
  have cblock7_1 : scan CVerify7 1 1 = true := by decide +kernel
  have cblock7_2 : scan CVerify7 2 1 = true := by decide +kernel
  have cblock7_3 : scan CVerify7 3 1 = true := by decide +kernel
  have cblock7_4 : scan CVerify7 4 1 = true := by decide +kernel
  have cblock7_5 : scan CVerify7 5 1 = true := by decide +kernel
  have cblock7_6 : scan CVerify7 6 1 = true := by decide +kernel
  have cblock7_7 : scan CVerify7 7 1 = true := by decide +kernel
  have cblock7_8 : scan CVerify7 8 1 = true := by decide +kernel
  have cblock7_9 : scan CVerify7 9 1 = true := by decide +kernel
  have cblock7_10 : scan CVerify7 10 1 = true := by decide +kernel
  have cblock7_11 : scan CVerify7 11 1 = true := by decide +kernel
  have cblock7_12 : scan CVerify7 12 1 = true := by decide +kernel
  have cblock7_13 : scan CVerify7 13 1 = true := by decide +kernel
  have cblock7_14 : scan CVerify7 14 1 = true := by decide +kernel
  have cblock7_15 : scan CVerify7 15 1 = true := by decide +kernel
  have cblock7_16 : scan CVerify7 16 1 = true := by decide +kernel
  have cblock7_17 : scan CVerify7 17 1 = true := by decide +kernel
  have cblock7_18 : scan CVerify7 18 1 = true := by decide +kernel
  have cblock7_19 : scan CVerify7 19 1 = true := by decide +kernel
  have cblock7_20 : scan CVerify7 20 1 = true := by decide +kernel
  have cblock7_21 : scan CVerify7 21 1 = true := by decide +kernel
  have cblock7_22 : scan CVerify7 22 1 = true := by decide +kernel
  have cblock7_23 : scan CVerify7 23 1 = true := by decide +kernel
  have cblock7_24 : scan CVerify7 24 1 = true := by decide +kernel
  have cblock7_25 : scan CVerify7 25 1 = true := by decide +kernel
  have cblock7_26 : scan CVerify7 26 1 = true := by decide +kernel
  have cblock7_27 : scan CVerify7 27 1 = true := by decide +kernel
  have cblock7_28 : scan CVerify7 28 1 = true := by decide +kernel
  have cblock7_29 : scan CVerify7 29 1 = true := by decide +kernel
  have cblock7_30 : scan CVerify7 30 1 = true := by decide +kernel
  have cblock7_31 : scan CVerify7 31 1 = true := by decide +kernel
  have cblock7_32 : scan CVerify7 32 1 = true := by decide +kernel
  have cblock7_33 : scan CVerify7 33 1 = true := by decide +kernel
  have cblock7_34 : scan CVerify7 34 1 = true := by decide +kernel
  have cblock7_35 : scan CVerify7 35 1 = true := by decide +kernel
  have cblock7_36 : scan CVerify7 36 1 = true := by decide +kernel
  have cblock7_37 : scan CVerify7 37 1 = true := by decide +kernel
  change scan CVerify7 0 38 = true
  exact scan_cat (m := 1) (n := 37) cblock7_0 (scan_cat (m := 1) (n := 36) cblock7_1 (scan_cat (m := 1) (n := 35) cblock7_2 (scan_cat (m := 1) (n := 34) cblock7_3 (scan_cat (m := 1) (n := 33) cblock7_4 (scan_cat (m := 1) (n := 32) cblock7_5 (scan_cat (m := 1) (n := 31) cblock7_6 (scan_cat (m := 1) (n := 30) cblock7_7 (scan_cat (m := 1) (n := 29) cblock7_8 (scan_cat (m := 1) (n := 28) cblock7_9 (scan_cat (m := 1) (n := 27) cblock7_10 (scan_cat (m := 1) (n := 26) cblock7_11 (scan_cat (m := 1) (n := 25) cblock7_12 (scan_cat (m := 1) (n := 24) cblock7_13 (scan_cat (m := 1) (n := 23) cblock7_14 (scan_cat (m := 1) (n := 22) cblock7_15 (scan_cat (m := 1) (n := 21) cblock7_16 (scan_cat (m := 1) (n := 20) cblock7_17 (scan_cat (m := 1) (n := 19) cblock7_18 (scan_cat (m := 1) (n := 18) cblock7_19 (scan_cat (m := 1) (n := 17) cblock7_20 (scan_cat (m := 1) (n := 16) cblock7_21 (scan_cat (m := 1) (n := 15) cblock7_22 (scan_cat (m := 1) (n := 14) cblock7_23 (scan_cat (m := 1) (n := 13) cblock7_24 (scan_cat (m := 1) (n := 12) cblock7_25 (scan_cat (m := 1) (n := 11) cblock7_26 (scan_cat (m := 1) (n := 10) cblock7_27 (scan_cat (m := 1) (n := 9) cblock7_28 (scan_cat (m := 1) (n := 8) cblock7_29 (scan_cat (m := 1) (n := 7) cblock7_30 (scan_cat (m := 1) (n := 6) cblock7_31 (scan_cat (m := 1) (n := 5) cblock7_32 (scan_cat (m := 1) (n := 4) cblock7_33 (scan_cat (m := 1) (n := 3) cblock7_34 (scan_cat (m := 1) (n := 2) cblock7_35 (scan_cat (m := 1) (n := 1) cblock7_36 (cblock7_37)))))))))))))))))))))))))))))))))))))

lemma ccover7 : ∀ A : Mat 7, Good A → ∃ i : Fin cr7.size, Reindex A (colex 7 cr7[i]) := by
  exact oct_cover_step cr6 cr7 cj7 (by decide +kernel) ccover6 cchecked7

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
lemma cchecked8 : scan CVerify8 0 cr7.size = true := by
  have cblock8_0 : scan CVerify8 0 1 = true := by decide +kernel
  have cblock8_1 : scan CVerify8 1 1 = true := by decide +kernel
  have cblock8_2 : scan CVerify8 2 1 = true := by decide +kernel
  have cblock8_3 : scan CVerify8 3 1 = true := by decide +kernel
  have cblock8_4 : scan CVerify8 4 1 = true := by decide +kernel
  have cblock8_5 : scan CVerify8 5 1 = true := by decide +kernel
  have cblock8_6 : scan CVerify8 6 1 = true := by decide +kernel
  have cblock8_7 : scan CVerify8 7 1 = true := by decide +kernel
  have cblock8_8 : scan CVerify8 8 1 = true := by decide +kernel
  have cblock8_9 : scan CVerify8 9 1 = true := by decide +kernel
  have cblock8_10 : scan CVerify8 10 1 = true := by decide +kernel
  have cblock8_11 : scan CVerify8 11 1 = true := by decide +kernel
  have cblock8_12 : scan CVerify8 12 1 = true := by decide +kernel
  have cblock8_13 : scan CVerify8 13 1 = true := by decide +kernel
  have cblock8_14 : scan CVerify8 14 1 = true := by decide +kernel
  have cblock8_15 : scan CVerify8 15 1 = true := by decide +kernel
  have cblock8_16 : scan CVerify8 16 1 = true := by decide +kernel
  have cblock8_17 : scan CVerify8 17 1 = true := by decide +kernel
  have cblock8_18 : scan CVerify8 18 1 = true := by decide +kernel
  have cblock8_19 : scan CVerify8 19 1 = true := by decide +kernel
  have cblock8_20 : scan CVerify8 20 1 = true := by decide +kernel
  have cblock8_21 : scan CVerify8 21 1 = true := by decide +kernel
  have cblock8_22 : scan CVerify8 22 1 = true := by decide +kernel
  have cblock8_23 : scan CVerify8 23 1 = true := by decide +kernel
  have cblock8_24 : scan CVerify8 24 1 = true := by decide +kernel
  have cblock8_25 : scan CVerify8 25 1 = true := by decide +kernel
  have cblock8_26 : scan CVerify8 26 1 = true := by decide +kernel
  have cblock8_27 : scan CVerify8 27 1 = true := by decide +kernel
  have cblock8_28 : scan CVerify8 28 1 = true := by decide +kernel
  have cblock8_29 : scan CVerify8 29 1 = true := by decide +kernel
  have cblock8_30 : scan CVerify8 30 1 = true := by decide +kernel
  have cblock8_31 : scan CVerify8 31 1 = true := by decide +kernel
  have cblock8_32 : scan CVerify8 32 1 = true := by decide +kernel
  have cblock8_33 : scan CVerify8 33 1 = true := by decide +kernel
  have cblock8_34 : scan CVerify8 34 1 = true := by decide +kernel
  have cblock8_35 : scan CVerify8 35 1 = true := by decide +kernel
  have cblock8_36 : scan CVerify8 36 1 = true := by decide +kernel
  have cblock8_37 : scan CVerify8 37 1 = true := by decide +kernel
  have cblock8_38 : scan CVerify8 38 1 = true := by decide +kernel
  have cblock8_39 : scan CVerify8 39 1 = true := by decide +kernel
  have cblock8_40 : scan CVerify8 40 1 = true := by decide +kernel
  have cblock8_41 : scan CVerify8 41 1 = true := by decide +kernel
  have cblock8_42 : scan CVerify8 42 1 = true := by decide +kernel
  have cblock8_43 : scan CVerify8 43 1 = true := by decide +kernel
  have cblock8_44 : scan CVerify8 44 1 = true := by decide +kernel
  have cblock8_45 : scan CVerify8 45 1 = true := by decide +kernel
  have cblock8_46 : scan CVerify8 46 1 = true := by decide +kernel
  have cblock8_47 : scan CVerify8 47 1 = true := by decide +kernel
  have cblock8_48 : scan CVerify8 48 1 = true := by decide +kernel
  have cblock8_49 : scan CVerify8 49 1 = true := by decide +kernel
  have cblock8_50 : scan CVerify8 50 1 = true := by decide +kernel
  have cblock8_51 : scan CVerify8 51 1 = true := by decide +kernel
  have cblock8_52 : scan CVerify8 52 1 = true := by decide +kernel
  have cblock8_53 : scan CVerify8 53 1 = true := by decide +kernel
  have cblock8_54 : scan CVerify8 54 1 = true := by decide +kernel
  have cblock8_55 : scan CVerify8 55 1 = true := by decide +kernel
  have cblock8_56 : scan CVerify8 56 1 = true := by decide +kernel
  have cblock8_57 : scan CVerify8 57 1 = true := by decide +kernel
  have cblock8_58 : scan CVerify8 58 1 = true := by decide +kernel
  have cblock8_59 : scan CVerify8 59 1 = true := by decide +kernel
  have cblock8_60 : scan CVerify8 60 1 = true := by decide +kernel
  have cblock8_61 : scan CVerify8 61 1 = true := by decide +kernel
  have cblock8_62 : scan CVerify8 62 1 = true := by decide +kernel
  have cblock8_63 : scan CVerify8 63 1 = true := by decide +kernel
  have cblock8_64 : scan CVerify8 64 1 = true := by decide +kernel
  have cblock8_65 : scan CVerify8 65 1 = true := by decide +kernel
  have cblock8_66 : scan CVerify8 66 1 = true := by decide +kernel
  have cblock8_67 : scan CVerify8 67 1 = true := by decide +kernel
  have cblock8_68 : scan CVerify8 68 1 = true := by decide +kernel
  have cblock8_69 : scan CVerify8 69 1 = true := by decide +kernel
  have cblock8_70 : scan CVerify8 70 1 = true := by decide +kernel
  have cblock8_71 : scan CVerify8 71 1 = true := by decide +kernel
  have cblock8_72 : scan CVerify8 72 1 = true := by decide +kernel
  have cblock8_73 : scan CVerify8 73 1 = true := by decide +kernel
  have cblock8_74 : scan CVerify8 74 1 = true := by decide +kernel
  have cblock8_75 : scan CVerify8 75 1 = true := by decide +kernel
  have cblock8_76 : scan CVerify8 76 1 = true := by decide +kernel
  have cblock8_77 : scan CVerify8 77 1 = true := by decide +kernel
  have cblock8_78 : scan CVerify8 78 1 = true := by decide +kernel
  have cblock8_79 : scan CVerify8 79 1 = true := by decide +kernel
  have cblock8_80 : scan CVerify8 80 1 = true := by decide +kernel
  have cblock8_81 : scan CVerify8 81 1 = true := by decide +kernel
  have cblock8_82 : scan CVerify8 82 1 = true := by decide +kernel
  have cblock8_83 : scan CVerify8 83 1 = true := by decide +kernel
  have cblock8_84 : scan CVerify8 84 1 = true := by decide +kernel
  have cblock8_85 : scan CVerify8 85 1 = true := by decide +kernel
  have cblock8_86 : scan CVerify8 86 1 = true := by decide +kernel
  have cblock8_87 : scan CVerify8 87 1 = true := by decide +kernel
  have cblock8_88 : scan CVerify8 88 1 = true := by decide +kernel
  have cblock8_89 : scan CVerify8 89 1 = true := by decide +kernel
  have cblock8_90 : scan CVerify8 90 1 = true := by decide +kernel
  have cblock8_91 : scan CVerify8 91 1 = true := by decide +kernel
  have cblock8_92 : scan CVerify8 92 1 = true := by decide +kernel
  have cblock8_93 : scan CVerify8 93 1 = true := by decide +kernel
  have cblock8_94 : scan CVerify8 94 1 = true := by decide +kernel
  have cblock8_95 : scan CVerify8 95 1 = true := by decide +kernel
  have cblock8_96 : scan CVerify8 96 1 = true := by decide +kernel
  have cblock8_97 : scan CVerify8 97 1 = true := by decide +kernel
  have cblock8_98 : scan CVerify8 98 1 = true := by decide +kernel
  have cblock8_99 : scan CVerify8 99 1 = true := by decide +kernel
  have cblock8_100 : scan CVerify8 100 1 = true := by decide +kernel
  have cblock8_101 : scan CVerify8 101 1 = true := by decide +kernel
  have cblock8_102 : scan CVerify8 102 1 = true := by decide +kernel
  have cblock8_103 : scan CVerify8 103 1 = true := by decide +kernel
  have cblock8_104 : scan CVerify8 104 1 = true := by decide +kernel
  have cblock8_105 : scan CVerify8 105 1 = true := by decide +kernel
  have cblock8_106 : scan CVerify8 106 1 = true := by decide +kernel
  change scan CVerify8 0 107 = true
  exact scan_cat (m := 1) (n := 106) cblock8_0 (scan_cat (m := 1) (n := 105) cblock8_1 (scan_cat (m := 1) (n := 104) cblock8_2 (scan_cat (m := 1) (n := 103) cblock8_3 (scan_cat (m := 1) (n := 102) cblock8_4 (scan_cat (m := 1) (n := 101) cblock8_5 (scan_cat (m := 1) (n := 100) cblock8_6 (scan_cat (m := 1) (n := 99) cblock8_7 (scan_cat (m := 1) (n := 98) cblock8_8 (scan_cat (m := 1) (n := 97) cblock8_9 (scan_cat (m := 1) (n := 96) cblock8_10 (scan_cat (m := 1) (n := 95) cblock8_11 (scan_cat (m := 1) (n := 94) cblock8_12 (scan_cat (m := 1) (n := 93) cblock8_13 (scan_cat (m := 1) (n := 92) cblock8_14 (scan_cat (m := 1) (n := 91) cblock8_15 (scan_cat (m := 1) (n := 90) cblock8_16 (scan_cat (m := 1) (n := 89) cblock8_17 (scan_cat (m := 1) (n := 88) cblock8_18 (scan_cat (m := 1) (n := 87) cblock8_19 (scan_cat (m := 1) (n := 86) cblock8_20 (scan_cat (m := 1) (n := 85) cblock8_21 (scan_cat (m := 1) (n := 84) cblock8_22 (scan_cat (m := 1) (n := 83) cblock8_23 (scan_cat (m := 1) (n := 82) cblock8_24 (scan_cat (m := 1) (n := 81) cblock8_25 (scan_cat (m := 1) (n := 80) cblock8_26 (scan_cat (m := 1) (n := 79) cblock8_27 (scan_cat (m := 1) (n := 78) cblock8_28 (scan_cat (m := 1) (n := 77) cblock8_29 (scan_cat (m := 1) (n := 76) cblock8_30 (scan_cat (m := 1) (n := 75) cblock8_31 (scan_cat (m := 1) (n := 74) cblock8_32 (scan_cat (m := 1) (n := 73) cblock8_33 (scan_cat (m := 1) (n := 72) cblock8_34 (scan_cat (m := 1) (n := 71) cblock8_35 (scan_cat (m := 1) (n := 70) cblock8_36 (scan_cat (m := 1) (n := 69) cblock8_37 (scan_cat (m := 1) (n := 68) cblock8_38 (scan_cat (m := 1) (n := 67) cblock8_39 (scan_cat (m := 1) (n := 66) cblock8_40 (scan_cat (m := 1) (n := 65) cblock8_41 (scan_cat (m := 1) (n := 64) cblock8_42 (scan_cat (m := 1) (n := 63) cblock8_43 (scan_cat (m := 1) (n := 62) cblock8_44 (scan_cat (m := 1) (n := 61) cblock8_45 (scan_cat (m := 1) (n := 60) cblock8_46 (scan_cat (m := 1) (n := 59) cblock8_47 (scan_cat (m := 1) (n := 58) cblock8_48 (scan_cat (m := 1) (n := 57) cblock8_49 (scan_cat (m := 1) (n := 56) cblock8_50 (scan_cat (m := 1) (n := 55) cblock8_51 (scan_cat (m := 1) (n := 54) cblock8_52 (scan_cat (m := 1) (n := 53) cblock8_53 (scan_cat (m := 1) (n := 52) cblock8_54 (scan_cat (m := 1) (n := 51) cblock8_55 (scan_cat (m := 1) (n := 50) cblock8_56 (scan_cat (m := 1) (n := 49) cblock8_57 (scan_cat (m := 1) (n := 48) cblock8_58 (scan_cat (m := 1) (n := 47) cblock8_59 (scan_cat (m := 1) (n := 46) cblock8_60 (scan_cat (m := 1) (n := 45) cblock8_61 (scan_cat (m := 1) (n := 44) cblock8_62 (scan_cat (m := 1) (n := 43) cblock8_63 (scan_cat (m := 1) (n := 42) cblock8_64 (scan_cat (m := 1) (n := 41) cblock8_65 (scan_cat (m := 1) (n := 40) cblock8_66 (scan_cat (m := 1) (n := 39) cblock8_67 (scan_cat (m := 1) (n := 38) cblock8_68 (scan_cat (m := 1) (n := 37) cblock8_69 (scan_cat (m := 1) (n := 36) cblock8_70 (scan_cat (m := 1) (n := 35) cblock8_71 (scan_cat (m := 1) (n := 34) cblock8_72 (scan_cat (m := 1) (n := 33) cblock8_73 (scan_cat (m := 1) (n := 32) cblock8_74 (scan_cat (m := 1) (n := 31) cblock8_75 (scan_cat (m := 1) (n := 30) cblock8_76 (scan_cat (m := 1) (n := 29) cblock8_77 (scan_cat (m := 1) (n := 28) cblock8_78 (scan_cat (m := 1) (n := 27) cblock8_79 (scan_cat (m := 1) (n := 26) cblock8_80 (scan_cat (m := 1) (n := 25) cblock8_81 (scan_cat (m := 1) (n := 24) cblock8_82 (scan_cat (m := 1) (n := 23) cblock8_83 (scan_cat (m := 1) (n := 22) cblock8_84 (scan_cat (m := 1) (n := 21) cblock8_85 (scan_cat (m := 1) (n := 20) cblock8_86 (scan_cat (m := 1) (n := 19) cblock8_87 (scan_cat (m := 1) (n := 18) cblock8_88 (scan_cat (m := 1) (n := 17) cblock8_89 (scan_cat (m := 1) (n := 16) cblock8_90 (scan_cat (m := 1) (n := 15) cblock8_91 (scan_cat (m := 1) (n := 14) cblock8_92 (scan_cat (m := 1) (n := 13) cblock8_93 (scan_cat (m := 1) (n := 12) cblock8_94 (scan_cat (m := 1) (n := 11) cblock8_95 (scan_cat (m := 1) (n := 10) cblock8_96 (scan_cat (m := 1) (n := 9) cblock8_97 (scan_cat (m := 1) (n := 8) cblock8_98 (scan_cat (m := 1) (n := 7) cblock8_99 (scan_cat (m := 1) (n := 6) cblock8_100 (scan_cat (m := 1) (n := 5) cblock8_101 (scan_cat (m := 1) (n := 4) cblock8_102 (scan_cat (m := 1) (n := 3) cblock8_103 (scan_cat (m := 1) (n := 2) cblock8_104 (scan_cat (m := 1) (n := 1) cblock8_105 (cblock8_106))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

lemma ccover8 : ∀ A : Mat 8, Good A → ∃ i : Fin cr8.size, Reindex A (colex 8 cr8[i]) := by
  exact oct_cover_step cr7 cr8 cj8 (by decide +kernel) ccover7 cchecked8

end E23Certificate

/- Splitting extensions over admissible masks. -/
namespace E23Certificate
variable {gate : ℤ → Prop}
open scoped Classical
open Finset

def useMasks (js : Array ℕ) (i : ℕ) : List ℕ :=
  (List.range 64).filter fun a => valid (jumpAt 7 js i a)

def nextMask (j b : ℕ) (e : Bool) : ℕ :=
  let v (k : ℕ) := if k = 6 then e.toNat else (b / 2^k) % 2
  let w (k : ℕ) := v ((j / 2^(4*k)) % 16 % 7)
  w 0 + 2*w 1 + 4*w 2 + 8*w 3 + 16*w 4 + 32*w 5 + 64*w 6

lemma nextMask_eq (j b : ℕ) (e : Bool) :
    nextMask j b e = traceCode (fun u : Fin 7 =>
      Fin.lastCases e (fun i : Fin 6 => fastBit b i) (imageAt (n := 7) j u)) := by
  let v (k : ℕ) := if k = 6 then e.toNat else (b / 2^k) % 2
  have bit (a : ℕ) : (fastBit b a).toNat = b / 2^a % 2 := by
    unfold fastBit
    by_cases h : b / 2^a % 2 = 1 <;> simp [h]
    omega
  have hv (i : Fin 7) :
      (Fin.lastCases (motive := fun _ => Bool) e (fun i : Fin 6 => fastBit b i) i).toNat =
        v i.val := by
    refine Fin.lastCases ?_ (fun u => ?_) i
    · rfl
    · have h : u.val ≠ 6 := by omega
      simp [v,h,bit]
  have code (s : Fin 7 → Bool) : traceCode s =
      (s 0).toNat + 2*(s 1).toNat + 4*(s 2).toNat + 8*(s 3).toNat +
      16*(s 4).toNat + 32*(s 5).toNat + 64*(s 6).toNat := by
    change (((((((0*2 + (if s 6 then 1 else 0))*2 + (if s 5 then 1 else 0))*2 +
      (if s 4 then 1 else 0))*2 + (if s 3 then 1 else 0))*2 + (if s 2 then 1 else 0))*2 +
      (if s 1 then 1 else 0))*2 + (if s 0 then 1 else 0)) = _
    have hb (x : Bool) : (if x then (1:ℕ) else 0) = x.toNat := by cases x <;> rfl
    simp only [hb]
    ring
  rw [code]
  simp only [hv]
  rfl

def octType (js ks : Array ℕ) (i a b : ℕ) (e : Bool) : ℕ :=
  let j := jumpAt 7 js i a
  targetAt 8 (jumpAt 8 ks (targetAt 7 j) (nextMask j b e))

def options (a b : ℕ) : List Bool :=
  if a &&& b = 0 then [false,true] else [false]

lemma valid_overlap {a b : ℕ} (ha : a < 64) (_hb : b < 64) :
    (a &&& b = 0) ↔ ∀ i : Fin 6, ¬ (fastBit a i = true ∧ fastBit b i = true) := by
  constructor
  · intro h i
    have hh := congrArg (fun x : ℕ => x.testBit i.val) h
    change (a &&& b).testBit i = (0:ℕ).testBit i at hh
    simp [Nat.testBit_and] at hh
    simp [fastBit_eq]
    exact hh
  · intro h
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_and]
    by_cases hi : i < 6
    · have ht := h ⟨i,hi⟩
      simp [fastBit_eq] at ht
      simp
      grind
    · have ht : a < 2 ^ i := ha.trans_le (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (by omega : 6 ≤ i))
      simp [Nat.testBit_eq_false_of_lt ht]

end E23Certificate

/- Attach the contribution of each extension to its eight-vertex graph. -/
namespace E23Certificate
variable {gate : ℤ → Prop}
open scoped Classical
open Finset

def foldPack {α : Type} (f : α → ℤ × ℕ) : List α → ℤ × ℕ
  | [] => (0,0)
  | a :: l => packAdd (f a) (foldPack f l)

lemma pack_flatMap {α : Type} (bits : ℕ) (f : α → List (ℕ × ℤ)) (l : List α) :
    pack bits (l.flatMap f) = foldPack (fun a => pack bits (f a)) l := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.flatMap_cons,pack_append,ih]; rfl

def sqDigit (z a : ℕ) : ℤ := ((z / 2^(11*a) % 2048 : ℕ) : ℤ) - 1024

end E23Certificate

/- Two consecutive verified extensions identify a labeled pair of traces. -/
namespace E23Certificate
variable {gate : ℤ → Prop}
open scoped Classical
open Finset

def Jumps (n : ℕ) (ar arr js : Array ℕ) : Prop :=
  ∀ (i : Fin ar.size) (s : ℕ), s < 2 ^ n →
    let j := jumpAt (n+1) js i.val s
    (valid j = true ↔ independenceTest (colex n ar[i]) (fun u => fastBit s u) = true) ∧
    (valid j = true → (targetAt (n+1) j < arr.size ∧ injTest (imageAt (n := n+1) j) = true ∧
      checkUpper (n+1) (appendCode n ar[i] s) arr[targetAt (n+1) j]! (imageAt j) = true))

lemma independent_iff {n : ℕ} (R : Mat n) (s : Fin n → Bool) :
    independenceTest R s = true ↔ ∀ i j, s i = true → s j = true → R i j = false := by
  simp only [independenceTest, List.all_eq_true, List.mem_finRange, forall_const]
  grind

lemma pattern_legal (R : Mat 6) {a b : ℕ} (ha : a < 64) (hb : b < 64) {e : Bool}
    (h : Good (pattern R a b e)) :
    independenceTest R (fun i => fastBit a i) = true ∧
    independenceTest R (fun i => fastBit b i) = true ∧ (e = true → a &&& b = 0) := by
  have h₇ := good_on h (Fin.castSucc : Fin 7 → Fin 8)
  have he : on (pattern R a b e) Fin.castSucc = newVertex R (fun i => fastBit a i) := by
    funext i j
    simp [pattern,on]
  rw [he] at h₇
  have ho := (independent_iff _ _).mp (independence_of_good h)
  refine ⟨independence_of_good h₇,(independent_iff _ _).mpr ?_, fun ee => (valid_overlap ha hb).mpr ?_⟩
  · intro i j hi hj
    simpa using ho i.castSucc j.castSucc (by simpa using hi) (by simpa using hj)
  · intro i hi
    have hu := ho i.castSucc (Fin.last 6) (by simpa using hi.2) (by rw [Fin.lastCases_last]; exact ee)
    rw [newVertex_org_last] at hu
    exact Bool.noConfusion (hi.1.symm.trans hu)

lemma next_independent (R : Mat 6) {a b : ℕ} (ha : a < 64) (hb : b < 64) {e : Bool}
    (h : independenceTest R (fun i => fastBit b i) = true)
    (he : e = true → a &&& b = 0) :
    independenceTest (newVertex R (fun i => fastBit a i))
      (Fin.lastCases e (fun i => fastBit b i)) = true := by
  have hv := (independent_iff _ _).mp h
  have hm (i : Fin 6) (u : e = true) (v : fastBit b i = true) : fastBit a i = false := by
    have ht := (valid_overlap ha hb).mp (he u) i
    grind
  apply (independent_iff _ _).mpr
  intro i j
  refine Fin.lastCases ?_ (fun u => ?_) i <;> refine Fin.lastCases ?_ (fun w => ?_) j
  · simp only [newVertex_last_last, implies_true]
  · simp only [Fin.lastCases_last, Fin.lastCases_castSucc, newVertex_last_org]
    exact hm _
  · simp only [Fin.lastCases_last, Fin.lastCases_castSucc, newVertex_org_last]
    exact fun a b => hm _ b a
  · simp only [Fin.lastCases_castSucc, newVertex_org_org]
    exact hv _ _

lemma on_freezeLast {n : ℕ} (R : Mat n) (s : Fin n → Bool) (p : Equiv.Perm (Fin n)) :
    on (newVertex R s) (freezeLast p) = newVertex (on R p) (s ∘ p) := by
  funext i j
  refine Fin.lastCases ?_ (fun u => ?_) i <;> refine Fin.lastCases ?_ (fun w => ?_) j <;>
    simp [on,freezeLast]

lemma jump_apply {n : ℕ} {ar arr js : Array ℕ} (ch : Jumps n ar arr js)
    (i : Fin ar.size) (hr : ar[i] < 2^(tri n)) (s : Fin n → Bool)
    (hi : independenceTest (colex n ar[i]) s = true) :
    let j := jumpAt (n+1) js i.val (traceCode s)
    targetAt (n+1) j < arr.size ∧ Function.Injective (imageAt (n := n+1) j) ∧
      on (newVertex (colex n ar[i]) s) (imageAt j) = colex (n+1) arr[targetAt (n+1) j]! := by
  have h := ch i (traceCode s) (traceCode_lt s)
  have hp : (fun u : Fin n => fastBit (traceCode s) u) = s :=
    funext fun u => (fastBit_eq _ _).trans (traceCode_testBit s u)
  dsimp only at h
  rw [hp] at h
  obtain ⟨ht,hf,he⟩ := h.2 (h.1.mpr hi)
  have he' := checkUpper_sound he
  rw [read_append hr, hp] at he'
  exact ⟨ht, injTest_sound hf, he'⟩
lemma sixBound : ∀ i : Fin cr6.size, cr6[i] < 2^(tri 6) := by decide +kernel

lemma type_sound {ar arr js ks : Array ℕ} (h₇ : Jumps 6 cr6 ar js) (h₈ : Jumps 7 ar arr ks)
    (bound : ∀ i : Fin ar.size, ar[i] < 2^(tri 7))
    (i : Fin cr6.size) {a b : ℕ} (ha : a < 64) (hb : b < 64) (e : Bool)
    (ia : valid (jumpAt 7 js i a) = true) (ib : valid (jumpAt 7 js i b) = true)
    (he : e = true → a &&& b = 0) :
    let k := octType js ks i a b e
    k < arr.size ∧ Reindex (pattern (colex 6 cr6[i]) a b e) (colex 8 arr[k]!) := by
  let R := colex 6 cr6[i]
  let S := newVertex R (fun u => fastBit a u)
  let t : Fin 7 → Bool := Fin.lastCases e (fun i => fastBit b i)
  let j := jumpAt 7 js i a
  have hr : ∀ i : Fin cr6.size, cr6[i] < 2^(tri 6) := sixBound
  have hd := jump_apply h₇ i (hr i) _ ((h₇ i a ha).1.mp ia)
  dsimp only at hd
  rw [traceCode_fastBit (n := 6) ha] at hd
  let p := Equiv.ofBijective (imageAt (n := 7) j)
    ⟨hd.2.1,Finite.surjective_of_injective hd.2.1⟩
  let k : Fin ar.size := ⟨targetAt 7 j,hd.1⟩
  have hx : on S p = colex 7 ar[k] := hd.2.2.trans
    (congrArg (colex 7) (getElem!_pos ar _ hd.1))
  have hg : independenceTest S t = true := next_independent R ha hb ((h₇ i b hb).1.mp ib) he
  have hw : independenceTest (colex 7 ar[k]) (t ∘ p) = true := by
    rw [← hx,independent_iff]
    exact fun u v => (independent_iff _ _).mp hg (p u) (p v)
  have hd' := jump_apply h₈ k (bound k) (t ∘ p) hw
  have hs : Reindex (pattern R a b e) (newVertex (colex 7 ar[k]) (t ∘ p)) :=
    ⟨freezeLast p, (on_freezeLast S t p).trans (by rw [hx])⟩
  let l := jumpAt 8 ks k.val (traceCode (t ∘ p))
  let q := Equiv.ofBijective (imageAt (n := 8) l)
    ⟨hd'.2.1,Finite.surjective_of_injective hd'.2.1⟩
  have hty : octType js ks i a b e = targetAt 8 l := by
    unfold octType
    dsimp only
    rw [nextMask_eq]
    rfl
  dsimp only
  rw [hty]
  exact ⟨hd'.1,reindex_trans hs ⟨q,hd'.2.2⟩⟩

end E23Certificate

/- The sum of the weights against induced copy counts is nonnegative
under the assumption that all cuts fail. -/
namespace E23Certificate
variable {gate : ℤ → Prop}
open scoped Classical
open Finset

abbrev Bundle (gate : ℤ → Prop) := Fin cr6.size × List (ℕ × Rule gate)

def evalCounts {α : Type} (f : α → ℤ) (L : List α) : ℤ := (L.map f).sum

lemma eval_flatMap {α β : Type} (f : β → ℤ) (g : α → List β) (L : List α) :
    evalCounts f (L.flatMap g) = evalCounts (fun a => evalCounts f (g a)) L := by
  induction L with
  | nil => rfl
  | cons a L ih => simp [evalCounts] at ih ⊢; exact ih

lemma eval_masks (js : Array ℕ) (i : ℕ) (f : ℕ → ℤ)
    (h : ∀ a, a < 64 → valid (jumpAt 7 js i a) ≠ true → f a = 0) :
    evalCounts f (useMasks js i) = ∑ a ∈ range 64, f a := by
  unfold evalCounts useMasks
  rw [← List.sum_toFinset f (List.nodup_range.filter _)]
  apply sum_subset
  · intro a ha
    simpa only [List.mem_toFinset,List.mem_filter,List.mem_range,mem_range] using
      (List.mem_filter.mp (List.mem_toFinset.mp ha)).1
  · intro a ha hm
    exact h a (mem_range.mp ha) fun e =>
      hm (List.mem_toFinset.mpr (List.mem_filter.mpr ⟨List.mem_range.mpr (mem_range.mp ha),e⟩))

lemma eval_masks_eq (js : Array ℕ) (i : ℕ) (f g : ℕ → ℤ)
    (eq : ∀ a, a < 64 → valid (jumpAt 7 js i a) = true → f a = g a)
    (z : ∀ a, a < 64 → valid (jumpAt 7 js i a) ≠ true → g a = 0) :
    evalCounts f (useMasks js i) = ∑ a ∈ range 64, g a := by
  rw [← eval_masks js i g z]
  apply congrArg List.sum
  refine List.map_congr_left fun a ha => ?_
  obtain ⟨u,v⟩ := List.mem_filter.mp ha
  exact eq a (List.mem_range.mp u) v

lemma eval_options (a b : ℕ) (f g : Bool → ℤ)
    (eq : ∀ e, (e = true → a &&& b = 0) → f e = g e)
    (z : a &&& b ≠ 0 → g true = 0) :
    evalCounts f (options a b) = ∑ e, g e := by
  have hf := eq false (by simp)
  by_cases hab : a &&& b = 0
  · simp [evalCounts,options,hab,hf,eq true (fun _ => hab),add_comm]
  · simp [evalCounts,options,hab,hf,z hab]

noncomputable def freq (G : SimpleGraph (Fin 25)) (arr : Array ℕ) (k : ℕ) : ℤ :=
  if k < arr.size then copies G (colex 8 arr[k]!) else 0

lemma weighted_nonneg (G : SimpleGraph (Fin 25)) (high : gate (edges G))
    (no : ∀ c, 52 ≤ loss G c) (R : Mat 6) (rs : List (ℕ × Rule gate)) :
    0 ≤ ∑ a ∈ range 64, ∑ b ∈ range 64, ∑ e : Bool,
      tally R a b e rs * copies G (pattern R a b e) := by
  induction rs with
  | nil => simp [tally]
  | cons q qs ih =>
    obtain ⟨w,r⟩ := q
    have st := mul_nonneg (Int.natCast_nonneg w)
      (sum_extensions G (by simp) high no R r)
    simp only [tally,add_mul,mul_assoc,sum_add_distrib]
    apply add_nonneg _ ih
    simp only [mul_sum] at st
    refine le_trans st (le_of_eq ?_)
    refine sum_congr rfl fun a ha => sum_congr rfl fun b hb => sum_congr rfl fun e _ => ?_
    rw [quickScore_eq (mem_range.mp ha) (mem_range.mp hb)]

end E23Certificate

/- Expand a square of an ordered pair sum according to how many of the
two indices are repeated in the second pair. -/

namespace E23Certificate
variable {gate : ℤ → Prop}
open Finset

lemma double_nonneg {V : Type} [DecidableEq V] (S : Finset V) (size : S.card = 21)
    (Z : V → V → ℤ) (sym : ∀ a b, Z a b = Z b a) :
    0 ≤ ∑ a ∈ S, ∑ b ∈ S.erase a, ∑ x ∈ (S.erase a).erase b,
      ∑ y ∈ ((S.erase a).erase b).erase x,
        Z a b * (342 * Z x y + 38 * (Z a x + Z b x) + 2 * Z a b) := by
  let F (T : Finset V) := ∑ x ∈ T, ∑ y ∈ T.erase x, Z x y
  have remove (T : Finset V) (a : V) (ha : a ∈ T) :
      F T = F (T.erase a) + 2 * ∑ x ∈ T.erase a, Z a x := by
    have split (x : V) (hx : x ∈ T.erase a) :
        (∑ y ∈ T.erase x, Z x y) = (∑ y ∈ (T.erase a).erase x, Z x y) + Z a x := by
      rw [erase_right_comm, sym a x]
      exact (sum_erase_add _ _ (mem_erase.mpr ⟨(mem_erase.mp hx).1.symm, ha⟩)).symm
    unfold F
    rw [← sum_erase_add T _ ha, sum_congr rfl split, sum_add_distrib]
    ring
  refine le_trans (show 0 ≤ F S * (342 * F S) by
    rw [← mul_assoc, mul_comm (F S) 342, mul_assoc]
    exact mul_nonneg (by decide) (mul_self_nonneg _)) (le_of_eq ?_)
  rw [show F S = ∑ a ∈ S, ∑ b ∈ S.erase a, Z a b from rfl, sum_mul]
  refine sum_congr rfl fun a ha => ?_
  rw [sum_mul]
  refine sum_congr rfl fun b hb => ?_
  let U := (S.erase a).erase b
  have hu : U.card = 19 := by
    rw [show U = (S.erase a).erase b from rfl, card_erase_of_mem hb, card_erase_of_mem ha, size]
  simp only [← mul_sum]
  apply congrArg (Z a b * ·)
  change 342 * F S = _
  rw [remove S a ha, remove _ b hb, ← sum_erase_add _ (Z a) hb]
  simp only [sum_add_distrib, ← mul_sum]
  rw [outside_const U hu (Z a), outside_const U hu (Z b),
    outside_const U hu (fun _ => Z a b), sum_const, hu, nsmul_eq_mul, Nat.cast_ofNat]
  unfold F
  ring

end E23Certificate

/- A square of a rooted pair sum, including overlapping ordered pairs. -/

namespace E23Certificate
variable {gate : ℤ → Prop}
open scoped Classical BigOperators
open Finset

def pat4 (R : Mat 4) (a b : ℕ) (e : Bool) : Mat 6 :=
  newVertex (newVertex R (fun i => fastBit a i)) (Fin.lastCases e (fun i => fastBit b i))

def doubleScore (Z : ℕ → ℕ → Bool → ℤ) (a b : ℕ) (e : Bool) (x y : ℕ) (h : Bool) : ℤ :=
  Z a b e * (342 * Z (x%16) (y%16) h + 38 * (Z a (x%16) (fastBit x 4) +
    Z b (x%16) (fastBit x 5)) + 2 * Z a b e)

lemma fourBits {a b : ℕ} (ha : a < 16) (hb : b < 16)
    (h : ∀ i : Fin 4, fastBit a i = fastBit b i) : a = b := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < 4
  · simpa only [fastBit_eq] using h ⟨i,hi⟩
  have pow : 16 ≤ 2^i := Nat.pow_le_pow_right (by decide : 0 < 2) (show 4 ≤ i by omega)
  rw [Nat.testBit_lt_two_pow (ha.trans_le pow), Nat.testBit_lt_two_pow (hb.trans_le pow)]

lemma pat4_injective {R S : Mat 4} {a b c d : ℕ} {e f : Bool}
    (ha : a < 16) (hb : b < 16) (hc : c < 16) (hd : d < 16)
    (h : pat4 R a b e = pat4 S c d f) :
    R = S ∧ a = c ∧ b = d ∧ e = f := by
  have get (i j) := congrFun (congrFun h i) j
  refine ⟨?_, fourBits ha hc ?_, fourBits hb hd ?_, ?_⟩
  · funext i j
    simpa only [pat4, newVertex_org_org, newVertex_org_last, Fin.lastCases_castSucc, Fin.lastCases_last] using get i.castSucc.castSucc j.castSucc.castSucc
  · intro i
    simpa only [pat4, newVertex_org_org, newVertex_org_last, Fin.lastCases_castSucc, Fin.lastCases_last] using get i.castSucc.castSucc (Fin.last 4).castSucc
  · intro i
    simpa only [pat4, newVertex_org_org, newVertex_org_last, Fin.lastCases_castSucc, Fin.lastCases_last] using get i.castSucc.castSucc (Fin.last 5)
  · simpa only [pat4, newVertex_org_org, newVertex_org_last, Fin.lastCases_castSucc, Fin.lastCases_last] using get (Fin.last 4).castSucc (Fin.last 5)

lemma sample_pat4 {V : Type} (G : SimpleGraph V) (p : Fin 4 → V) (u v : V) :
    sample G (Fin.append p ![u,v]) =
      pat4 (sample G p) (traceCode (fun i => decide (G.Adj (p i) u)))
        (traceCode (fun i => decide (G.Adj (p i) v))) (decide (G.Adj u v)) := by
  have pair : ![u,v] = (Fin.snoc (Fin.cons u Fin.elim0) v : Fin 2 → V) := by
    funext i
    fin_cases i <;> rfl
  rw [pair, Fin.append_snoc, ← Fin.snoc_eq_append, sample_snoc, sample_snoc]
  unfold pat4
  simp only [fastBit_eq, traceCode_testBit]
  congr 1
  funext i
  induction i using Fin.lastCases <;> simp only [Fin.snoc_last, Fin.snoc_castSucc, Fin.lastCases_last, Fin.lastCases_castSucc]

lemma pickPattern {m k n : ℕ} (T : Mat k → ℕ → ℕ → Bool → Mat n)
    (inj : ∀ {R S : Mat k} {a b c d : ℕ} {e f : Bool},
      a < m → b < m → c < m → d < m → T R a b e = T S c d f →
      R = S ∧ a = c ∧ b = d ∧ e = f)
    (R S : Mat k) (c d : ℕ) (f : Bool) (hc : c < m) (hd : d < m)
    (z : ℕ → ℕ → Bool → ℤ) :
    (∑ a ∈ range m, ∑ b ∈ range m, ∑ e : Bool,
      if T S c d f = T R a b e then z a b e else 0) =
      if S = R then z c d f else 0 := by
  rw [sum_eq_single_of_mem c (mem_range.mpr hc)]
  · rw [sum_eq_single_of_mem d (mem_range.mpr hd)]
    · rw [sum_eq_single_of_mem f (mem_univ f)]
      · by_cases eq : S = R
        · subst S; simp
        · rw [if_neg eq, if_neg (fun h => eq (inj hc hd hc hd h).1)]
      · intro e _ ne
        exact if_neg (fun h => ne (inj hc hd hc hd h).2.2.2.symm)
    · intro b hb ne
      refine sum_eq_zero fun e _ => if_neg ?_
      exact fun h => ne (inj hc hd hc (mem_range.mp hb) h).2.2.1.symm
  · intro a ha ne
    refine sum_eq_zero fun b hb => sum_eq_zero fun e _ => if_neg ?_
    exact fun h => ne (inj hc hd (mem_range.mp ha) (mem_range.mp hb) h).2.1.symm

lemma octOutside (p : Fin 4 → Fin 25) (u v : Fin 25) :
    univ \ univ.image (Fin.append p ![u,v]) = ((univ \ univ.image p).erase u).erase v := by
  ext i
  simp only [mem_sdiff,mem_erase,mem_image,mem_univ,true_and,not_exists]
  rw [Fin.forall_fin_add (m := 4) (n := 2)]
  simp only [Fin.forall_fin_two, Fin.append_left, Fin.append_right,
    Matrix.cons_val_zero, Matrix.cons_val_one, ← ne_eq, ne_comm]
  tauto

noncomputable def octTrace (G : SimpleGraph (Fin 25)) {k : ℕ} (p : Fin k → Fin 25)
    (u : Fin 25) : ℕ := traceCode (fun i => decide (G.Adj (p i) u))

lemma octTrace_pair (G : SimpleGraph (Fin 25)) (p : Fin 4 → Fin 25) (u v w : Fin 25) :
    octTrace G (Fin.append p ![u,v]) w % 16 = octTrace G p w ∧
    fastBit (octTrace G (Fin.append p ![u,v]) w) 4 = decide (G.Adj u w) ∧
    fastBit (octTrace G (Fin.append p ![u,v]) w) 5 = decide (G.Adj v w) := by
  let a := fun i => decide (G.Adj (Fin.append p ![u,v] i) w)
  let b := fun i => decide (G.Adj (p i) w)
  have last (i : Fin 2) : fastBit (traceCode a) (Fin.natAdd 4 i).val =
      decide (G.Adj (![u,v] i) w) := by
    rw [fastBit_eq, traceCode_testBit]
    simp only [a, Fin.append_right]
  refine ⟨?_, last 0, last 1⟩
  apply Nat.eq_of_testBit_eq
  intro i
  change (traceCode a % 2^4).testBit i = (traceCode b).testBit i
  rw [Nat.testBit_mod_two_pow]
  by_cases hi : i < 4
  · have eq := traceCode_testBit a (Fin.castAdd 2 ⟨i,hi⟩)
    simp only [a, Fin.append_left] at eq
    simp only [decide_eq_true hi, Bool.true_and]
    exact eq.trans (traceCode_testBit b ⟨i,hi⟩).symm
  · have small := (traceCode_lt b).trans_le (Nat.pow_le_pow_right (by decide : 0 < 2)
      (show 4 ≤ i by omega))
    simp [hi,Nat.testBit_lt_two_pow small]

lemma double_sum (G : SimpleGraph (Fin 25)) (R : Mat 4) (Z : ℕ → ℕ → Bool → ℤ)
    (sym : ∀ a b e, Z a b e = Z b a e) :
    0 ≤ ∑ a ∈ range 16, ∑ b ∈ range 16, ∑ e : Bool,
      ∑ x ∈ range 64, ∑ y ∈ range 64, ∑ h : Bool,
        doubleScore Z a b e x y h * copies G (pattern (pat4 R a b e) x y h) := by
  simp only [sum_copies_mul,
    sum_comm (s := (univ : Finset Bool)) (t := (univ : Finset (Fin 8 → Fin 25)).filter Function.Injective),
    sum_comm (s := range 64) (t := (univ : Finset (Fin 8 → Fin 25)).filter Function.Injective),
    sum_comm (s := range 16) (t := (univ : Finset (Fin 8 → Fin 25)).filter Function.Injective)]
  rw [sum_append_distinct (k := 6), sum_append_distinct (k := 4)]
  refine sum_nonneg fun p hp => ?_
  let g (u v : Fin 25) := Z (octTrace G p u) (octTrace G p v) (decide (G.Adj u v))
  have gs (u v) : g u v = g v u := by
    unfold g
    rw [SimpleGraph.adj_comm, sym]
  have size : (univ \ univ.image p).card = 21 := by
    rw [card_sdiff_of_subset (subset_univ _), card_image_of_injective _ (mem_filter.mp hp).2,
      card_univ, card_univ, Fintype.card_fin, Fintype.card_fin]
  have cell (u v w z : Fin 25) :
      (∑ a ∈ range 16, ∑ b ∈ range 16, ∑ e : Bool,
        ∑ x ∈ range 64, ∑ y ∈ range 64, ∑ h : Bool,
          if sample G (Fin.append (Fin.append p ![u,v]) ![w,z]) = pattern (pat4 R a b e) x y h
          then doubleScore Z a b e x y h else 0) =
      if sample G p = R then
        g u v * (342 * g w z + 38 * (g u w + g v w) + 2 * g u v) else 0 := by
    let q : Fin 6 → Fin 25 := Fin.append p ![u,v]
    rw [sample_pattern]
    have first (a b e) := pickPattern pattern pattern_injective (pat4 R a b e) (sample G q)
      (octTrace G q w) (octTrace G q z) (decide (G.Adj w z))
      (traceCode_lt _) (traceCode_lt _) (doubleScore Z a b e)
    simp only [octTrace, q] at first
    conv_lhs =>
      arg 2; ext a; arg 2; ext b; arg 2; ext e
      erw [first a b e]
    rw [sample_pat4]
    have second := pickPattern pat4 pat4_injective R (sample G p) (octTrace G p u)
      (octTrace G p v) (decide (G.Adj u v)) (traceCode_lt _) (traceCode_lt _)
      (fun a b e => doubleScore Z a b e (octTrace G q w) (octTrace G q z) (decide (G.Adj w z)))
    unfold octTrace q at second
    erw [second]
    obtain ⟨hw, hu, hv⟩ := octTrace_pair G p u v w
    have hz := (octTrace_pair G p u v z).1
    unfold octTrace at hw hu hv hz
    simp only [doubleScore, hw, hu, hv, hz, g, octTrace]
  simp_rw [octOutside, cell]
  by_cases eq : sample G p = R
  · simp only [if_pos eq]
    exact double_nonneg _ size g gs
  · simp [eq]

end E23Certificate

/- Permute the six labeled roots while keeping both outside vertices fixed. -/
namespace E23Certificate
variable {gate : ℤ → Prop}
open Finset

def reorder (p : Fin 6 → Fin 6) (a : ℕ) := traceCode (fun i => fastBit a (p i))

lemma reorder_bits (p : Fin 6 → Fin 6) (a : ℕ) (i : Fin 6) :
    fastBit (reorder p a) i = fastBit a (p i) :=
  (fastBit_eq _ _).trans (traceCode_testBit _ i)

lemma reorder_inv (p : Equiv.Perm (Fin 6)) {a : ℕ} (ha : a < 64) :
    reorder p.symm (reorder p a) = a := by
  rw [reorder]
  simp only [reorder_bits, Equiv.apply_symm_apply]
  exact traceCode_fastBit (n := 6) ha

lemma reorder_sum (p : Equiv.Perm (Fin 6)) (f : ℕ → ℤ) :
    ∑ a ∈ range 64, f a = ∑ a ∈ range 64, f (reorder p a) := by
  symm
  apply sum_bij' (fun a _ => reorder p a) (fun a _ => reorder p.symm a)
  · exact fun _ _ => mem_range.mpr (traceCode_lt (n := 6) _)
  · exact fun _ _ => mem_range.mpr (traceCode_lt (n := 6) _)
  · exact fun _ h => reorder_inv p (mem_range.mp h)
  · exact fun _ h => reorder_inv p.symm (mem_range.mp h)
  · exact fun _ _ => rfl

lemma pattern_on (p : Equiv.Perm (Fin 6)) (R : Mat 6) (x y : ℕ) (h : Bool) :
    on (pattern R x y h) (freezeLast (freezeLast p)) =
      pattern (on R p) (reorder p x) (reorder p y) h := by
  unfold pattern
  rw [on_freezeLast, on_freezeLast]
  simp only [reorder_bits]
  apply congrArg (newVertex _)
  funext i
  refine Fin.lastCases ?_ (fun u => ?_) i <;>
    simp only [Function.comp_apply, freezeLast, Equiv.coe_fn_mk, Fin.lastCases_last, Fin.lastCases_castSucc]

lemma change_root (G : SimpleGraph (Fin 25)) (p : Equiv.Perm (Fin 6)) (R : Mat 6)
    (f : ℕ → ℕ → Bool → ℤ) :
    (∑ x ∈ range 64, ∑ y ∈ range 64, ∑ h : Bool,
      f x y h * copies G (pattern (on R p) x y h)) =
    ∑ x ∈ range 64, ∑ y ∈ range 64, ∑ h : Bool,
      f (reorder p x) (reorder p y) h * copies G (pattern R x y h) := by
  rw [reorder_sum p]
  refine sum_congr rfl fun x _ => ?_
  rw [reorder_sum p]
  refine sum_congr rfl fun y _ => sum_congr rfl fun h _ => ?_
  rw [copies_reindex G (show Reindex (pattern R x y h) _ from
    ⟨freezeLast (freezeLast p), pattern_on p R x y h⟩)]

def shuffle (j a : ℕ) : ℕ :=
  let w (k : ℕ) := (a / 2^((j / 2^(4*k)) % 16 % 6)) % 2
  w 0 + 2*w 1 + 4*w 2 + 8*w 3 + 16*w 4 + 32*w 5

lemma reorder_fast (j a : ℕ) : reorder (imageAt (n := 6) j) a = shuffle j a := by
  have bit (b : ℕ) : (fastBit a b).toNat = a / 2^b % 2 := by
    unfold fastBit
    by_cases h : a / 2^b % 2 = 1 <;> simp [h]
    omega
  have code (s : Fin 6 → Bool) : traceCode s =
      (s 0).toNat + 2*(s 1).toNat + 4*(s 2).toNat + 8*(s 3).toNat +
      16*(s 4).toNat + 32*(s 5).toNat := by
    change ((((((0*2 + (if s 5 then 1 else 0))*2 + (if s 4 then 1 else 0))*2 +
      (if s 3 then 1 else 0))*2 + (if s 2 then 1 else 0))*2 +
      (if s 1 then 1 else 0))*2 + (if s 0 then 1 else 0)) = _
    have hb (x : Bool) : (if x then (1:ℕ) else 0) = x.toNat := by cases x <;> rfl
    simp only [hb]
    ring
  simp only [reorder, code, bit]
  rfl

end E23Certificate

/- Exchange the two vertices added to a four-vertex root. This lets us
evaluate one contribution for each unordered pair of traces. -/
namespace E23Certificate
variable {gate : ℤ → Prop}
open Finset

def orient (a b : ℕ) : ℤ := if a < b then 2 else if a = b then 1 else 0

lemma orient_sum (S : Finset ℕ) (L : ℕ → ℕ → ℤ) (sym : ∀ a b, L a b = L b a) :
    (∑ a ∈ S, ∑ b ∈ S, orient a b * L a b) = ∑ a ∈ S, ∑ b ∈ S, L a b := by
  have pair (a b : ℕ) :
      orient a b * L a b + orient b a * L b a = 2 * L a b := by
    rw [sym b a, ← add_mul]
    have h : orient a b + orient b a = 2 := by unfold orient; split_ifs <;> omega
    rw [h]
  have h := sum_congr (s₁ := S) rfl (fun a _ => sum_congr (s₁ := S) rfl (fun b _ => pair a b))
  simp only [sum_add_distrib, ← mul_sum] at h
  rw [sum_comm (f := fun a b => orient b a * L b a)] at h
  omega

def swap45 : Equiv.Perm (Fin 6) := Equiv.swap 4 5

lemma swap45_pat4 (R : Mat 4) (a b : ℕ) (e : Bool) :
    on (pat4 R a b e) swap45 = pat4 R b a e := by
  have fix (k : Fin 4) : swap45 k.castSucc.castSucc = k.castSucc.castSucc := by
    fin_cases k <;> rfl
  have x : swap45 (Fin.last 5) = (Fin.last 4).castSucc := rfl
  have y : swap45 (Fin.last 4).castSucc = Fin.last 5 := rfl
  funext i j
  refine Fin.lastCases ?_ (fun u => Fin.lastCases ?_ (fun i => ?_) u) i <;>
    refine Fin.lastCases ?_ (fun v => Fin.lastCases ?_ (fun j => ?_) v) j <;>
    simp only [on, x, y, fix, pat4, newVertex_org_org, newVertex_org_last,
      newVertex_last_org, newVertex_last_last, Fin.lastCases_castSucc, Fin.lastCases_last]

lemma swap45_low (x : ℕ) : reorder swap45 x % 16 = x % 16 := by
  apply Nat.eq_of_testBit_eq
  intro i
  change (reorder swap45 x % 2^4).testBit i = (x % 2^4).testBit i
  rw [Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow]
  by_cases hi : i < 4
  · have fix (k : Fin 4) : swap45 k.castSucc.castSucc = k.castSucc.castSucc := by
      fin_cases k <;> rfl
    have eq := reorder_bits swap45 x (⟨i,hi⟩ : Fin 4).castSucc.castSucc
    rw [fix, fastBit_eq, fastBit_eq] at eq
    exact congrArg (fun z => decide (i < 4) && z) eq
  · simp [hi]

lemma double_swap (Z : ℕ → ℕ → Bool → ℤ) (sym : ∀ a b e, Z a b e = Z b a e)
    (a b : ℕ) (e : Bool) (x y : ℕ) (h : Bool) :
    doubleScore Z a b e (reorder swap45 x) (reorder swap45 y) h =
    doubleScore Z b a e x y h := by
  have s4 : fastBit (reorder swap45 x) 4 = fastBit x 5 := reorder_bits swap45 x 4
  have s5 : fastBit (reorder swap45 x) 5 = fastBit x 4 := reorder_bits swap45 x 5
  unfold doubleScore
  rw [swap45_low, swap45_low, s4, s5, sym a b e, add_comm (Z a (x % 16) _)]

lemma double_half (G : SimpleGraph (Fin 25)) (R : Mat 4) (Z : ℕ → ℕ → Bool → ℤ)
    (sym : ∀ a b e, Z a b e = Z b a e) :
    0 ≤ ∑ a ∈ range 16, ∑ b ∈ range 16, ∑ e : Bool,
      ∑ x ∈ range 64, ∑ y ∈ range 64, ∑ h : Bool,
        (orient a b * doubleScore Z a b e x y h) * copies G (pattern (pat4 R a b e) x y h) := by
  let L (a b : ℕ) := ∑ e : Bool, ∑ x ∈ range 64, ∑ y ∈ range 64, ∑ h : Bool,
    doubleScore Z a b e x y h * copies G (pattern (pat4 R a b e) x y h)
  have flip (a b : ℕ) : L a b = L b a := by
    refine sum_congr rfl fun e _ => ?_
    have eq := change_root G swap45 (pat4 R b a e) (doubleScore Z a b e)
    simp only [swap45_pat4, double_swap Z sym] at eq
    exact eq
  simp only [mul_assoc, ← mul_sum]
  rw [orient_sum (range 16) L flip]
  exact double_sum G R Z sym

end E23Certificate

/- Form the Gram matrix using one signed positional encoding per input vector.
Bounding the total weight ensures that its offset entries never carry. -/

namespace E23Certificate
variable {gate : ℤ → Prop}

abbrev ScaleData := List (ℕ × ℕ)

def vecWidth : ℕ := 12
def gramWidth : ℕ := 64
def vecCap : ℕ := 2 ^ (vecWidth-1)
def gramOffset : ℕ := 2 ^ (gramWidth-1)
def gramBase : ℕ := 2 ^ gramWidth

def vecEntry (u i : ℕ) : ℤ :=
  ((u / 2^(vecWidth*i) % (2*vecCap) : ℕ) : ℤ) - vecCap

def index4 (codes a b : ℕ) (e : Bool) : ℕ :=
  if a < 16 ∧ b < 16 then codes / 2^(7*(min a b + 16*max a b + 256*e.toNat)) % 128 else 0

def vector4 (codes u a b : ℕ) (e : Bool) : ℤ :=
  vecEntry u (index4 codes a b e)

lemma vector4_symm (codes u a b : ℕ) (e : Bool) :
    vector4 codes u a b e = vector4 codes u b a e := by
  unfold vector4 index4
  simp only [min_comm, max_comm, and_comm]

def gram (g : Array ℕ) (i j : ℕ) : ℤ :=
  ((g[i]! / 2^(gramWidth*j) % gramBase : ℕ) : ℤ) - gramOffset

def gramDot (i j : ℕ) : ScaleData → ℤ
  | [] => 0
  | (r,u) :: t => (r : ℤ) * (vecEntry u i * vecEntry u j) + gramDot i j t

def gramMass : ScaleData → ℕ
  | [] => 0
  | (r,_) :: t => r + gramMass t

def gramDigits (f : ℕ → ℤ) : ℕ → ℕ → ℤ
  | 0, _ => 0
  | n+1, k => f k + (gramBase : ℤ) * gramDigits f n (k+1)

def gramRow (n i : ℕ) : ScaleData → ℤ
  | [] => gramDigits (fun _ => (gramOffset : ℤ)) n 0
  | (r,u) :: t => (r : ℤ) * vecEntry u i * gramDigits (vecEntry u) n 0 + gramRow n i t

def makeGram (n : ℕ) (w : ScaleData) : Array ℕ :=
  Array.ofFn (fun i : Fin n => (gramRow n i.val w).toNat)

def gramOK (g : Array ℕ) (w : ScaleData) : Bool :=
  decide (gramMass w * (vecCap*vecCap) < gramOffset) && (g == makeGram g.size w)

lemma vecEntry_bound (u i : ℕ) : (vecEntry u i).natAbs ≤ vecCap := by
  have h := Nat.mod_lt (u / 2^(vecWidth*i)) (show 0 < 2*vecCap by decide)
  unfold vecEntry
  omega

lemma gramDot_bound (w : ScaleData) (i j : ℕ) :
    (gramDot i j w).natAbs ≤ gramMass w * (vecCap*vecCap) := by
  induction w with
  | nil => simp [gramDot, gramMass]
  | cons q t ih =>
    obtain ⟨r,u⟩ := q
    rw [gramDot, gramMass, Nat.add_mul]
    refine (Int.natAbs_add_le _ _).trans (Nat.add_le_add ?_ ih)
    rw [Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_mul]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul (vecEntry_bound u i) (vecEntry_bound u j))

lemma gramDigits_linear (a : ℤ) (f g : ℕ → ℤ) (n k : ℕ) :
    a * gramDigits f n k + gramDigits g n k =
      gramDigits (fun j => a * f j + g j) n k := by
  induction n generalizing k with
  | zero => simp [gramDigits]
  | succ n ih =>
    simp only [gramDigits, ← ih]
    ring

lemma gramRow_eq (n i : ℕ) (w : ScaleData) :
    gramRow n i w = gramDigits (fun j => gramDot i j w + gramOffset) n 0 := by
  induction w with
  | nil => simp [gramRow, gramDot]
  | cons q t ih =>
    obtain ⟨r,u⟩ := q
    rw [gramRow, ih, gramDigits_linear]
    simp only [gramDot, mul_assoc, add_assoc]

lemma gramDigits_pos (f : ℕ → ℤ) (hf : ∀ i, 0 ≤ f i) (n k : ℕ) :
    0 ≤ gramDigits f n k := by
  induction n generalizing k with
  | zero => exact le_rfl
  | succ n ih =>
    rw [gramDigits]
    exact add_nonneg (hf _) (mul_nonneg (by positivity) (ih _))

lemma gramDigit (f : ℕ → ℤ) (hf : ∀ i, 0 ≤ f i ∧ f i < (gramBase : ℤ))
    (n k j : ℕ) (hj : j < n) :
    (((gramDigits f n k).toNat / gramBase ^ j % gramBase : ℕ) : ℤ) = f (k+j) := by
  induction n generalizing k j with
  | zero => omega
  | succ n ih =>
    have pos := gramDigits_pos f (fun i => (hf i).1) n (k+1)
    have small : (f k).toNat < gramBase := (Int.toNat_lt (hf k).1).mpr (hf k).2
    rw [gramDigits, Int.toNat_add (hf k).1 (mul_nonneg (by positivity) pos),
      Int.toNat_mul (by positivity) pos, Int.toNat_natCast]
    cases j with
    | zero =>
      rw [pow_zero, Nat.div_one, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt small,
        Int.toNat_of_nonneg (hf k).1, Nat.add_zero]
    | succ j =>
      rw [Nat.pow_succ', ← Nat.div_div_eq_div_mul,
        Nat.add_mul_div_left _ _ (by decide : 0 < gramBase), Nat.div_eq_of_lt small, zero_add,
        ih (k+1) j (by omega), show k+1+j = k+j.succ by omega]

lemma gram_checked {g : Array ℕ} {w : ScaleData} (ok : gramOK g w = true)
    {i j : ℕ} (hi : i < g.size) (hj : j < g.size) :
    gram g i j = gramDot i j w := by
  simp only [gramOK, Bool.and_eq_true_iff, decide_eq_true_eq, beq_iff_eq] at ok
  have eq : g[i]! = (makeGram g.size w)[i]! := congrArg (fun z : Array ℕ => z[i]!) ok.2
  have bound (v : ℕ) : 0 ≤ gramDot i v w + (gramOffset : ℤ) ∧
      gramDot i v w + (gramOffset : ℤ) < (gramBase : ℤ) := by
    have h := (gramDot_bound w i v).trans_lt ok.1
    have h' : gramBase = 2 * gramOffset := by decide
    omega
  unfold gram
  rw [eq, getElem!_pos _ _ (by simpa only [makeGram, Array.size_ofFn] using hi)]
  unfold makeGram
  rw [Array.getElem_ofFn, gramRow_eq, Nat.pow_mul]
  change (((gramDigits _ g.size 0).toNat / gramBase ^ j % gramBase : ℕ) : ℤ) - gramOffset = _
  rw [gramDigit _ bound g.size 0 j hj, zero_add, add_sub_cancel_right]
def fastDouble (codes : ℕ) (g : Array ℕ) (a b : ℕ) (e : Bool) (x y : ℕ) (h : Bool) : ℤ :=
  let i := index4 codes a b e
  342 * gram g i (index4 codes (x%16) (y%16) h) +
    38 * (gram g i (index4 codes a (x%16) (fastBit x 4)) +
          gram g i (index4 codes b (x%16) (fastBit x 5))) + 2 * gram g i i

lemma fastDouble_eq {g : Array ℕ} {w : ScaleData} (ok : gramOK g w = true)
    (codes : ℕ) (hi : ∀ a b e, index4 codes a b e < g.size)
    (a b : ℕ) (e : Bool) (x y : ℕ) (h : Bool) :
    fastDouble codes g a b e x y h =
      (w.map (fun q => (q.1 : ℤ) * doubleScore (vector4 codes q.2) a b e x y h)).sum := by
  simp only [fastDouble, gram_checked ok (hi _ _ _) (hi _ _ _)]
  clear ok
  induction w with
  | nil => simp [gramDot]
  | cons q t ih =>
    obtain ⟨r,u⟩ := q
    rw [List.map_cons, List.sum_cons, ← ih]
    simp only [gramDot, doubleScore, vector4]
    ring

end E23Certificate

/- Classify extensions with arbitrary integer weights. -/
namespace E23Certificate
variable {gate : ℤ → Prop}
open scoped Classical
open Finset

def reroute (js ks : Array ℕ) (i : ℕ) (f : ℕ → ℕ → Bool → ℤ) : List (ℕ × ℤ) :=
  (useMasks js i).flatMap fun a => (useMasks js i).flatMap fun b =>
    (options a b).map fun e => (octType js ks i a b e, f a b e)

lemma reroute_eq {ar arr js ks : Array ℕ} (h₇ : Jumps 6 cr6 ar js) (h₈ : Jumps 7 ar arr ks)
    (bound : ∀ i : Fin ar.size, ar[i] < 2^(tri 7))
    (G : SimpleGraph (Fin 25)) (tf : G.CliqueFree 3)
    (i : Fin cr6.size) (f : ℕ → ℕ → Bool → ℤ) :
    evalCounts (fun p => p.2 * freq G arr p.1) (reroute js ks i f) =
    ∑ a ∈ range 64, ∑ b ∈ range 64, ∑ e : Bool,
      f a b e * copies G (pattern (colex 6 cr6[i]) a b e) := by
  rw [reroute,eval_flatMap]
  refine eval_masks_eq js i _ _ ?_ ?_
  · intro a ha ia
    rw [eval_flatMap]
    refine eval_masks_eq js i _ _ ?_ ?_
    · intro b hb ib
      rw [evalCounts,List.map_map]
      refine eval_options a b _ _ ?_ ?_
      · intro e he
        have h := type_sound h₇ h₈ bound i ha hb e ia ib he
        simp only [Function.comp_apply,freq,if_pos h.1]
        exact congrArg (fun n => f a b e * n) (copies_reindex G h.2).symm
      · intro h
        rw [copies_bad G tf (fun p => h ((pattern_legal _ ha hb p).2.2 rfl)),mul_zero]
    · intro b hb ib
      refine sum_eq_zero fun e _ => ?_
      rw [copies_bad G tf (fun p => ib ((h₇ i b hb).1.mpr (pattern_legal _ ha hb p).2.1)),mul_zero]
  · intro a ha ia
    refine sum_eq_zero fun b hb => sum_eq_zero fun e _ => ?_
    rw [copies_bad G tf (fun p => ia ((h₇ i a ha).1.mpr
      (pattern_legal _ ha (mem_range.mp hb) p).1)),mul_zero]

end E23Certificate

/- The two outside vertices can be exchanged without changing the number
of labeled copies. Compute the graph type once for each unordered mask pair
and combine the two weights before packing the coefficients. -/
namespace E23Certificate
variable {gate : ℤ → Prop}
open scoped Classical
open Finset

def symweight (f : ℕ → ℕ → Bool → ℤ) (a b : ℕ) (e : Bool) : ℤ :=
  if a = b then f a b e else f a b e + f b a e

def symrow (js ks : Array ℕ) (i : ℕ) (f : ℕ → ℕ → Bool → ℤ) (a : ℕ) :
    List (ℕ × ℤ) :=
  ((useMasks js i).filter (fun b => decide (a ≤ b))).flatMap fun b =>
    (options a b).map fun e => (octType js ks i a b e, symweight f a b e)

def symroute (js ks : Array ℕ) (i : ℕ) (f : ℕ → ℕ → Bool → ℤ) : List (ℕ × ℤ) :=
  (useMasks js i).flatMap (symrow js ks i f)

def sympack (bits : ℕ) (js ks : Array ℕ) (i : ℕ) (f : ℕ → ℕ → Bool → ℤ) : ℤ × ℕ :=
  foldPack (fun a => pack bits (symrow js ks i f a)) (useMasks js i)

lemma sympack_eq (bits : ℕ) (js ks : Array ℕ) (i : ℕ) (f : ℕ → ℕ → Bool → ℤ) :
    pack bits (symroute js ks i f) = sympack bits js ks i f :=
  pack_flatMap _ _ _

lemma symcopies (G : SimpleGraph (Fin 25)) (R : Mat 6) (a b : ℕ) (e : Bool) :
    copies G (pattern R a b e) = copies G (pattern R b a e) := by
  let p := Equiv.swap (6 : Fin 8) 7
  have fix (k : Fin 6) : p k.castSucc.castSucc = k.castSucc.castSucc := by
    fin_cases k <;> rfl
  have x : p (Fin.last 7) = (Fin.last 6).castSucc := rfl
  have y : p (Fin.last 6).castSucc = Fin.last 7 := rfl
  refine copies_reindex G ⟨p, ?_⟩
  funext i j
  refine Fin.lastCases ?_ (fun u => Fin.lastCases ?_ (fun i => ?_) u) i <;>
    refine Fin.lastCases ?_ (fun v => Fin.lastCases ?_ (fun j => ?_) v) j <;>
    simp only [on, x, y, fix, pattern, newVertex_org_org, newVertex_org_last,
      newVertex_last_org, newVertex_last_last, Fin.lastCases_castSucc, Fin.lastCases_last]

lemma symweight_sum (G : SimpleGraph (Fin 25)) (R : Mat 6) (f : ℕ → ℕ → Bool → ℤ) :
    (∑ a ∈ range 64, ∑ b ∈ range 64, if a ≤ b then
      ∑ e : Bool, symweight f a b e * copies G (pattern R a b e) else 0) =
    ∑ a ∈ range 64, ∑ b ∈ range 64, ∑ e : Bool, f a b e * copies G (pattern R a b e) := by
  let F (a b : ℕ) := ∑ e : Bool, f a b e * copies G (pattern R a b e)
  let H (a b : ℕ) := if a ≤ b then
    ∑ e : Bool, symweight f a b e * copies G (pattern R a b e) else 0
  have pair (a b : ℕ) : H a b + H b a = F a b + F b a := by
    rcases lt_trichotomy a b with h|h|h
    · simp only [H, F, if_pos h.le, if_neg (not_le_of_gt h), add_zero, symweight,
        if_neg h.ne, add_mul, sum_add_distrib, symcopies G R b a]
    · subst b
      simp only [H, F, le_refl, if_true, symweight]
    · simp only [H, F, if_pos h.le, if_neg (not_le_of_gt h), zero_add, symweight,
        if_neg h.ne, add_mul, sum_add_distrib, symcopies G R a b]
      exact add_comm _ _
  have both := sum_congr (s₁ := range 64) rfl (fun a _ =>
    sum_congr (s₁ := range 64) rfl (fun b _ => pair a b))
  simp only [sum_add_distrib] at both
  rw [sum_comm (f := fun a b => H b a), sum_comm (f := fun a b => F b a)] at both
  change (∑ a ∈ range 64, ∑ b ∈ range 64, H a b) = ∑ a ∈ range 64, ∑ b ∈ range 64, F a b
  omega

lemma symfilter (g : ℕ → ℤ) (a : ℕ) (L : List ℕ) :
    evalCounts g (L.filter (fun b => decide (a ≤ b))) =
      evalCounts (fun b => if a ≤ b then g b else 0) L := by
  induction L with
  | nil => rfl
  | cons b L ih =>
    unfold evalCounts at *
    by_cases h : a ≤ b <;> simp [h, ih]

lemma symroute_eq {ar arr js ks : Array ℕ} (h₇ : Jumps 6 cr6 ar js) (h₈ : Jumps 7 ar arr ks)
    (bound : ∀ i : Fin ar.size, ar[i] < 2^(tri 7))
    (G : SimpleGraph (Fin 25)) (tf : G.CliqueFree 3)
    (i : Fin cr6.size) (f : ℕ → ℕ → Bool → ℤ) :
    evalCounts (fun p => p.2 * freq G arr p.1) (symroute js ks i f) =
    ∑ a ∈ range 64, ∑ b ∈ range 64, ∑ e : Bool,
      f a b e * copies G (pattern (colex 6 cr6[i]) a b e) := by
  rw [← symweight_sum, symroute, eval_flatMap]
  refine eval_masks_eq js i _ _ ?_ ?_
  · intro a ha ia
    rw [symrow, eval_flatMap, symfilter]
    refine eval_masks_eq js i _ _ ?_ ?_
    · intro b hb ib
      by_cases hle : a ≤ b
      · rw [if_pos hle, if_pos hle, evalCounts, List.map_map]
        refine eval_options a b _ _ ?_ ?_
        · intro e he
          have h := type_sound h₇ h₈ bound i ha hb e ia ib he
          simp only [Function.comp_apply, freq, if_pos h.1]
          exact congrArg (fun n => symweight f a b e * n) (copies_reindex G h.2).symm
        · intro h
          rw [copies_bad G tf (fun p => h ((pattern_legal _ ha hb p).2.2 rfl)),mul_zero]
      · simp [hle]
    · intro b hb ib
      split
      · refine sum_eq_zero fun e _ => ?_
        rw [copies_bad G tf (fun p => ib ((h₇ i b hb).1.mpr (pattern_legal _ ha hb p).2.1)),mul_zero]
      · rfl
  · intro a ha ia
    refine sum_eq_zero fun b hb => ?_
    split
    · refine sum_eq_zero fun e _ => ?_
      rw [copies_bad G tf (fun p => ia ((h₇ i a ha).1.mpr
        (pattern_legal _ ha (mem_range.mp hb) p).1)),mul_zero]
    · rfl

end E23Certificate

/- Symmetries of a four-vertex root. The same change of sign occurs in
both factors of the square and thus leaves the contribution unchanged. -/
namespace E23Certificate
variable {gate : ℤ → Prop}
open Finset

noncomputable def bareBill (G : SimpleGraph (Fin 25)) (R : Mat 4) (Z : ℕ → ℕ → Bool → ℤ)
    (a b : ℕ) (e : Bool) : ℤ :=
  ∑ x ∈ range 64, ∑ y ∈ range 64, ∑ h : Bool,
    doubleScore Z a b e x y h * copies G (pattern (pat4 R a b e) x y h)

def roll (p : Fin 4 → Fin 4) (x : ℕ) := traceCode (fun i => fastBit x (p i))

lemma roll_bits (p : Fin 4 → Fin 4) (a : ℕ) (i : Fin 4) :
    fastBit (roll p a) i = fastBit a (p i) :=
  (fastBit_eq _ _).trans (traceCode_testBit _ i)

lemma roll_pat4 (p : Equiv.Perm (Fin 4)) (R : Mat 4) (a b : ℕ) (e : Bool) :
    on (pat4 R a b e) (freezeLast (freezeLast p)) =
      pat4 (on R p) (roll p a) (roll p b) e := by
  unfold pat4
  rw [on_freezeLast, on_freezeLast]
  simp only [roll_bits]
  apply congrArg (newVertex _)
  funext i
  refine Fin.lastCases ?_ (fun u => ?_) i <;>
    simp only [Function.comp_apply, freezeLast, Equiv.coe_fn_mk, Fin.lastCases_last, Fin.lastCases_castSucc]

lemma roll_low (p : Equiv.Perm (Fin 4)) (x : ℕ) :
    reorder (freezeLast (freezeLast p)) x % 16 = roll p (x % 16) := by
  have bit (a : ℕ) (i : Fin 4) : fastBit (a % 16) i = fastBit a i := by
    rw [fastBit_eq, fastBit_eq]
    change (a % 2^4).testBit i = _
    rw [Nat.testBit_mod_two_pow, decide_eq_true i.isLt, Bool.true_and]
  apply fourBits (Nat.mod_lt _ (by decide)) (traceCode_lt _)
  intro i
  rw [bit, roll_bits, bit]
  have eq := reorder_bits (freezeLast (freezeLast p)) x i.castSucc.castSucc
  simp only [freezeLast, Equiv.coe_fn_mk, Fin.lastCases_castSucc] at eq
  exact eq

lemma double_roll (Z : ℕ → ℕ → Bool → ℤ) (p : Equiv.Perm (Fin 4))
    (hs : ∃ s : ℤ, s*s=1 ∧ ∀ x < 16, ∀ y < 16, ∀ h, Z (roll p x) (roll p y) h = s * Z x y h)
    {a b : ℕ} (ha : a < 16) (hb : b < 16) (e : Bool) (x y : ℕ) (h : Bool) :
    doubleScore Z (roll p a) (roll p b) e (reorder (freezeLast (freezeLast p)) x)
      (reorder (freezeLast (freezeLast p)) y) h = doubleScore Z a b e x y h := by
  obtain ⟨s, sq, hz⟩ := hs
  have bit (i : Fin 6) (hi : freezeLast (freezeLast p) i = i) :
      fastBit (reorder (freezeLast (freezeLast p)) x) i = fastBit x i := by
    rw [reorder_bits, hi]
  have h4 := bit (Fin.last 4).castSucc (by
    simp only [freezeLast, Equiv.coe_fn_mk, Fin.lastCases_castSucc, Fin.lastCases_last])
  have h5 := bit (Fin.last 5) (by
    simp only [freezeLast, Equiv.coe_fn_mk, Fin.lastCases_last])
  have hx : x % 16 < 16 := Nat.mod_lt _ (by decide)
  have hy : y % 16 < 16 := Nat.mod_lt _ (by decide)
  unfold doubleScore
  rw [roll_low, roll_low, show fastBit _ 4 = fastBit x 4 from h4, show fastBit _ 5 = fastBit x 5 from h5,
    hz a ha b hb, hz _ hx _ hy, hz a ha _ hx, hz b hb _ hx]
  calc
    _ = (s*s) * (Z a b e * (342 * Z (x%16) (y%16) h + 38 * (Z a (x%16) (fastBit x 4) +
        Z b (x%16) (fastBit x 5)) + 2 * Z a b e)) := by ring
    _ = _ := by rw [sq, one_mul]

lemma bareBill_roll (G : SimpleGraph (Fin 25)) (R : Mat 4) (Z : ℕ → ℕ → Bool → ℤ)
    (p : Equiv.Perm (Fin 4)) (hr : on R p = R)
    (hs : ∃ s : ℤ, s*s=1 ∧ ∀ x < 16, ∀ y < 16, ∀ h, Z (roll p x) (roll p y) h = s * Z x y h)
    {a b : ℕ} (ha : a < 16) (hb : b < 16) (e : Bool) :
    bareBill G R Z a b e = bareBill G R Z (roll p a) (roll p b) e := by
  have eq := change_root G (freezeLast (freezeLast p)) (pat4 R a b e)
    (doubleScore Z (roll p a) (roll p b) e)
  simp only [roll_pat4, hr, double_roll Z p hs ha hb] at eq
  exact eq.symm

lemma bareBill_swap (G : SimpleGraph (Fin 25)) (R : Mat 4) (Z : ℕ → ℕ → Bool → ℤ)
    (sym : ∀ a b e, Z a b e = Z b a e) (a b : ℕ) (e : Bool) :
    bareBill G R Z a b e = bareBill G R Z b a e := by
  have eq := change_root G swap45 (pat4 R b a e) (doubleScore Z a b e)
  simp only [swap45_pat4, double_swap Z sym] at eq
  exact eq

end E23Certificate

/- Initial six-vertex labelings for the pair inequalities. -/
namespace E23Certificate
variable {gate : ℤ → Prop}
open scoped Classical
open Finset

abbrev Key := ℕ × ℕ × Bool

def keyList (c : ℕ) : List Key :=
  (List.range 16).flatMap fun a => (List.range 16).flatMap fun b =>
    ([true,false].filter fun e => decide (a ≤ b ∧ index4 c a b e ≠ 0)).map fun e => (a,b,e)

def flagPerm (c : ℕ) (ps : Array ℕ) (k : Key) : ℕ :=
  ps[index4 c k.1 k.2.1 k.2.2]!

def fits (r c : ℕ) (ps : Array ℕ) (k : Key) : Bool :=
  let j := flagPerm c ps k
  let t := targetAt 6 j
  let R := pat4 (colex 4 r) k.1 k.2.1 k.2.2
  let P := on (colex 6 cr6[t]!) (imageAt (n := 6) j)
  (t < cr6.size) && injTest (imageAt (n := 6) j) &&
    (List.finRange 6).all (fun u => (List.finRange 6).all fun v => P u v == R u v)

def pairCost (c : ℕ) (g : Array ℕ) (k : Key) (x y : ℕ) (h : Bool) : ℤ :=
  orient k.1 k.2.1 * fastDouble c g k.1 k.2.1 k.2.2 x y h

end E23Certificate

/- Sum the verified pair terms against the induced graph counts. -/
namespace E23Certificate
variable {gate : ℤ → Prop}
open scoped Classical
open Finset

def keyOK (c : ℕ) (g : Array ℕ) (w : ScaleData) : Bool :=
  (0 < g.size) && w.all (fun p => vecEntry p.2 0 == 0) &&
  scan (fun a => scan (fun b =>
    (index4 c a b true < g.size) && (index4 c a b false < g.size)) 0 16) 0 16

lemma indexBound {c : ℕ} {g : Array ℕ} {w : ScaleData} (ok : keyOK c g w = true)
    (a b : ℕ) (e : Bool) : index4 c a b e < g.size := by
  simp only [keyOK,Bool.and_eq_true_iff,decide_eq_true_eq,scan,List.all_eq_true,List.mem_range,
    zero_add] at ok
  by_cases h : a < 16 ∧ b < 16
  · cases e
    · exact (ok.2 a h.1 b h.2).2
    · exact (ok.2 a h.1 b h.2).1
  · rw [index4,if_neg h]
    exact ok.1.1

noncomputable def bill (G : SimpleGraph (Fin 25)) (r c : ℕ) (g : Array ℕ) (k : Key) : ℤ :=
  ∑ x ∈ range 64, ∑ y ∈ range 64, ∑ h : Bool,
      pairCost c g k x y h * copies G (pattern (pat4 (colex 4 r) k.1 k.2.1 k.2.2) x y h)

lemma bill_total (G : SimpleGraph (Fin 25)) (r c : ℕ) (g : Array ℕ) (w : ScaleData)
    (hk : keyOK c g w = true) (hg : gramOK g w = true) :
    0 ≤ ∑ a ∈ range 16, ∑ b ∈ range 16, ∑ e : Bool, bill G r c g (a,b,e) := by
  simp only [bill,pairCost,fastDouble_eq hg c (indexBound hk)]
  clear hk hg
  induction w with
  | nil => simp
  | cons q w ih =>
    have h := mul_nonneg (Int.natCast_nonneg q.1)
      (double_half G (colex 4 r) (vector4 c q.2) (vector4_symm c q.2))
    simp only [List.map_cons,List.sum_cons,mul_add,add_mul,sum_add_distrib]
    apply add_nonneg _ ih
    simp only [mul_sum] at h
    refine le_trans h (le_of_eq ?_)
    refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => sum_congr rfl fun e _ =>
      sum_congr rfl fun x _ => sum_congr rfl fun y _ => sum_congr rfl fun h _ => ?_
    ring

lemma bill_keys (G : SimpleGraph (Fin 25)) (r c : ℕ) (g : Array ℕ) (w : ScaleData)
    (hk : keyOK c g w = true) (hg : gramOK g w = true) :
    0 ≤ evalCounts (bill G r c g) (keyList c) := by
  refine (bill_total G r c g w hk hg).trans (le_of_eq (Eq.symm ?_))
  have hz : ∀ q ∈ w, vecEntry q.2 0 = 0 := by
    simp only [keyOK,Bool.and_eq_true_iff,List.all_eq_true,beq_iff_eq] at hk
    exact hk.1.2
  have zero (a b : ℕ) (e : Bool) (bad : ¬ (a ≤ b ∧ index4 c a b e ≠ 0)) :
      bill G r c g (a,b,e) = 0 := by
    unfold bill
    refine sum_eq_zero fun x _ => sum_eq_zero fun y _ => sum_eq_zero fun h _ => ?_
    by_cases hab : a ≤ b
    · have h0 : index4 c a b e = 0 := by grind
      have z (q : ℕ × ℕ) (hq : q ∈ w) :
          (q.1 : ℤ) * doubleScore (vector4 c q.2) a b e x y h = 0 := by
        simp [doubleScore,vector4,h0,hz q hq]
      have em := List.map_congr_left (l := w) z
      simp only [pairCost,fastDouble_eq hg c (indexBound hk),em,List.map_const',
        List.sum_replicate_int,mul_zero,zero_mul]
    · have ha : ¬a < b := fun h => hab h.le
      simp [pairCost,orient,ha,ne_of_gt (lt_of_not_ge hab)]
  have sum16 (f : ℕ → ℤ) : evalCounts f (List.range 16) = ∑ a ∈ range 16, f a := by
    rw [evalCounts,← List.sum_toFinset f List.nodup_range,List.toFinset_range]
  rw [keyList,eval_flatMap,sum16]
  refine sum_congr rfl fun a _ => ?_
  rw [eval_flatMap,sum16]
  refine sum_congr rfl fun b _ => ?_
  simp only [List.filter_cons, List.filter_nil, decide_eq_true_eq]
  by_cases h : a ≤ b ∧ index4 c a b true ≠ 0 <;>
    by_cases k : a ≤ b ∧ index4 c a b false ≠ 0
  · simp only [if_pos h,if_pos k]; simp [evalCounts]
  · simp only [if_pos h,if_neg k]; simp [evalCounts,zero a b false k]
  · simp only [if_neg h,if_pos k]; simp [evalCounts,zero a b true h]
  · simp only [if_neg h,if_neg k]; simp [evalCounts,zero a b true h,zero a b false k]

end E23Certificate

/- Certify relabelings by checking how they act on the packed vector indices. -/
namespace E23Certificate
variable {gate : ℤ → Prop}
open scoped Classical
open Finset

abbrev RootAct := ℕ × ℕ

def rperm (d : RootAct) := imageAt (n := 4) d.1

def actSlot (d : RootAct) (i : ℕ) := d.2 / 2^(7*i) % 128

def checkAct (r c n : ℕ) (w : ScaleData) (d : RootAct) : Bool :=
  let p := rperm d
  let R := colex 4 r
  let test (x y : ℕ) (e : Bool) :=
    index4 c (roll p x) (roll p y) e == actSlot d (index4 c x y e)
  injTest p &&
    (List.finRange 4).all (fun u => (List.finRange 4).all fun v => R (p u) (p v) == R u v) &&
    scan (fun x => scan (fun y => test x y false && test x y true) 0 16) 0 16 &&
    w.all (fun q => [1,-1].any fun s : ℤ =>
      scan (fun i => vecEntry q.2 (actSlot d i) == s * vecEntry q.2 i) 0 n)

def moveKey (k : Key) (d : RootAct) : Key :=
  let a := roll (rperm d) k.1
  let b := roll (rperm d) k.2.1
  (min a b, max a b, k.2.2)

def orbitKeys (D : List RootAct) (k : Key) : List Key :=
  (k :: D.map (moveKey k)).eraseDups

def orbitOK (D : List RootAct) (k : Key) : Bool :=
  decide (k.1 < 16 ∧ k.2.1 < 16) &&
    (orbitKeys D k).all (fun j => orient j.1 j.2.1 == orient k.1 k.2.1)

lemma act_sound (G : SimpleGraph (Fin 25)) (r c : ℕ) (g : Array ℕ) (w : ScaleData)
    (hk : keyOK c g w = true) (d : RootAct) (hd : checkAct r c g.size w d = true)
    (q : ℕ × ℕ) (hq : q ∈ w) (a b : ℕ) (ha : a < 16) (hb : b < 16) (e : Bool) :
    let k := moveKey (a,b,e) d
    let B := bareBill G (colex 4 r) (vector4 c q.2)
    B a b e = B k.1 k.2.1 k.2.2 := by
  simp only [checkAct,Bool.and_eq_true_iff,List.all_eq_true,List.mem_finRange,forall_const,
    beq_iff_eq,scan,List.mem_range,zero_add,List.any_eq_true] at hd
  let p := Equiv.ofBijective (rperm d)
    ⟨injTest_sound hd.1.1.1,Finite.surjective_of_injective (injTest_sound hd.1.1.1)⟩
  have hr : on (colex 4 r) p = colex 4 r := funext fun u => funext (hd.1.1.2 u)
  have he : ∃ s : ℤ, s*s=1 ∧ ∀ x < 16, ∀ y < 16, ∀ h,
      vector4 c q.2 (roll p x) (roll p y) h = s * vector4 c q.2 x y h := by
    obtain ⟨s,hs,eq⟩ := hd.2 q hq
    refine ⟨s, ?_, ?_⟩
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
      rcases hs with rfl|rfl <;> decide
    intro x hx y hy h
    have hh : index4 c (roll p x) (roll p y) h = actSlot d (index4 c x y h) := by
      cases h
      · exact (hd.1.2 x hx y hy).1
      · exact (hd.1.2 x hx y hy).2
    rw [vector4, hh]
    exact eq _ (indexBound hk x y h)
  refine (bareBill_roll G _ _ p hr he ha hb e).trans ?_
  dsimp only [moveKey]
  rcases le_total (roll (rperm d) a) (roll (rperm d) b) with h|h
  · rw [min_eq_left h,max_eq_right h]; rfl
  · rw [min_eq_right h,max_eq_left h]
    exact bareBill_swap G _ _ (vector4_symm _ _) _ _ _

end E23Certificate

namespace E23Certificate
variable {gate : ℤ → Prop}
open scoped Classical
open Finset

def flagRows (js ks : Array ℕ) (c : ℕ) (ps g : Array ℕ) (D : List RootAct) (k : Key) : List (ℕ × ℤ) :=
  let j := flagPerm c ps k
  symroute js ks (targetAt 6 j) (fun x y h => (orbitKeys D k).length * pairCost c g k (shuffle j x) (shuffle j y) h)

lemma flag_sum {ar arr js ks : Array ℕ} (h₇ : Jumps 6 cr6 ar js) (h₈ : Jumps 7 ar arr ks)
    (bound : ∀ i : Fin ar.size, ar[i] < 2^(tri 7))
    (G : SimpleGraph (Fin 25)) (tf : G.CliqueFree 3)
    (r c : ℕ) (ps g : Array ℕ) (D : List RootAct) (k : Key) (ok : fits r c ps k = true) :
    evalCounts (fun p => p.2 * freq G arr p.1) (flagRows js ks c ps g D k) =
    (orbitKeys D k).length * bill G r c g k := by
  simp only [bill,mul_sum,← mul_assoc]
  simp only [fits,Bool.and_eq_true_iff,decide_eq_true_eq,List.all_eq_true,List.mem_finRange,
    forall_const,beq_iff_eq] at ok
  let j := flagPerm c ps k
  let i : Fin cr6.size := ⟨targetAt 6 j,ok.1.1⟩
  let p := Equiv.ofBijective (imageAt (n := 6) j)
    ⟨injTest_sound ok.1.2,Finite.surjective_of_injective (injTest_sound ok.1.2)⟩
  have he : on (colex 6 cr6[i]) p = pat4 (colex 4 r) k.1 k.2.1 k.2.2 := by
    have e : on (colex 6 cr6[targetAt 6 j]!) p = pat4 (colex 4 r) k.1 k.2.1 k.2.2 :=
      funext fun u => funext (ok.2 u)
    rw [getElem!_pos cr6 _ ok.1.1] at e
    exact e
  rw [← he,change_root]
  have h := symroute_eq h₇ h₈ bound G tf i (fun x y h => (orbitKeys D k).length * pairCost c g k (shuffle j x) (shuffle j y) h)
  have hs : reorder p = shuffle j := funext (reorder_fast j)
  simp only [hs]
  exact h

end E23Certificate

namespace E23Certificate
variable {gate : ℤ → Prop}
open scoped Classical
open Finset

def flagPack (bits : ℕ) (js ks : Array ℕ) (c : ℕ) (ps g : Array ℕ) (D : List RootAct)
    (L : List Key) : ℤ × ℕ :=
  foldPack (fun k =>
    let j := flagPerm c ps k
    sympack bits js ks (targetAt 6 j) (fun x y h =>
      (orbitKeys D k).length * pairCost c g k (shuffle j x) (shuffle j y) h)) L

lemma flagPack_eq (bits : ℕ) (js ks : Array ℕ) (c : ℕ) (ps g : Array ℕ) (D : List RootAct)
    (L : List Key) :
    pack bits (L.flatMap (flagRows js ks c ps g D)) = flagPack bits js ks c ps g D L := by
  rw [pack_flatMap]
  unfold flagPack
  apply congrArg (fun f => foldPack f L)
  funext k
  exact sympack_eq _ _ _ _ _

lemma combine_flags {bits : ℕ} {js ks ps g : Array ℕ} {c : ℕ} {D : List RootAct}
    {a b : List Key} {u v : ℤ × ℕ}
    (hu : flagPack bits js ks c ps g D a = u) (hv : flagPack bits js ks c ps g D b = v) :
    flagPack bits js ks c ps g D (a ++ b) = packAdd u v := by
  rw [← flagPack_eq, ← hu, ← hv, ← flagPack_eq, ← flagPack_eq, List.flatMap_append, pack_append]

end E23Certificate

/- Each representative contributes with multiplicity equal to its orbit size. -/
namespace E23Certificate
variable {gate : ℤ → Prop}
open scoped Classical
open Finset

lemma split_bill (G : SimpleGraph (Fin 25)) (r c : ℕ) (g : Array ℕ) (w : ScaleData)
    (hk : keyOK c g w = true) (hg : gramOK g w = true) (k : Key) :
    bill G r c g k = orient k.1 k.2.1 *
      (w.map fun q => (q.1 : ℤ) * bareBill G (colex 4 r) (vector4 c q.2) k.1 k.2.1 k.2.2).sum := by
  simp only [bill,pairCost,fastDouble_eq hg c (indexBound hk)]
  clear hg hk
  induction w with
  | nil => simp
  | cons q w ih =>
    simp only [List.map_cons,List.sum_cons,mul_add,add_mul,sum_add_distrib,ih]
    simp only [bareBill,mul_sum,mul_assoc]

lemma orbit_bill (G : SimpleGraph (Fin 25)) (r c : ℕ) (g : Array ℕ) (w : ScaleData)
    (hk : keyOK c g w = true) (hg : gramOK g w = true)
    (D : List RootAct) (hd : D.all (checkAct r c g.size w) = true)
    (k : Key) (ho : orbitOK D k = true) :
    evalCounts (bill G r c g) (orbitKeys D k) = (orbitKeys D k).length * bill G r c g k := by
  have eq (j : Key) (hj : j ∈ orbitKeys D k) : bill G r c g j = bill G r c g k := by
    simp only [orbitOK,Bool.and_eq_true_iff,decide_eq_true_eq,List.all_eq_true,beq_iff_eq] at ho
    rw [split_bill G r c g w hk hg j, split_bill G r c g w hk hg k,ho.2 j hj]
    congr 2
    apply List.map_congr_left
    intro q hq
    simp only [orbitKeys,List.mem_eraseDups,List.mem_cons,List.mem_map] at hj
    rcases hj with rfl|⟨d,hmem,rfl⟩
    · rfl
    · exact congrArg (fun n => (q.1 : ℤ) * n)
        (act_sound G r c g w hk d (List.all_eq_true.mp hd d hmem) q hq
          k.1 k.2.1 ho.1.1 ho.1.2 k.2.2).symm
  rw [evalCounts, List.map_congr_left eq, List.map_const', List.sum_replicate_int]

end E23Certificate

/- Add independent inequalities by concatenating their coefficient lists. -/
namespace E23Certificate
variable {gate : ℤ → Prop}
open scoped Classical
open Finset

def entries (js ks : Array ℕ) (B : List (Bundle gate)) : List (ℕ × ℤ) :=
  B.flatMap fun p => symroute js ks p.1 (fun a b e => tally (colex 6 cr6[p.1]) a b e p.2)

def partialPack (bits : ℕ) (js ks : Array ℕ) (B : List (Bundle gate)) : ℤ × ℕ :=
  foldPack (fun p => sympack bits js ks p.1 (fun a b e => tally (colex 6 cr6[p.1]) a b e p.2)) B

lemma pack_entries (bits : ℕ) (js ks : Array ℕ) (B : List (Bundle gate)) :
    pack bits (entries js ks B) = partialPack bits js ks B := by
  simp only [entries,partialPack,pack_flatMap,sympack_eq]

def Certified (gate : ℤ → Prop) (bits : ℕ) (arr : Array ℕ) (v : ℤ × ℕ) : Prop :=
  ∃ L, pack bits L = v ∧ ∀ G : SimpleGraph (Fin 25), G.CliqueFree 3 →
    gate (edges G) → (∀ c, 52 ≤ loss G c) →
    0 ≤ evalCounts (fun p => p.2 * freq G arr p.1) L

lemma Certified.add {bits : ℕ} {arr : Array ℕ} {v u : ℤ × ℕ}
    (hv : Certified gate bits arr v) (hu : Certified gate bits arr u) :
    Certified gate bits arr (packAdd v u) := by
  obtain ⟨L, rfl, h⟩ := hv
  obtain ⟨K, rfl, j⟩ := hu
  refine ⟨L ++ K,pack_append _ _ _,fun G tf high no => ?_⟩
  rw [evalCounts,List.map_append,List.sum_append]
  exact add_nonneg (h G tf high no) (j G tf high no)

lemma simple_cert {ar arr js ks : Array ℕ} (h₇ : Jumps 6 cr6 ar js) (h₈ : Jumps 7 ar arr ks)
    (bound : ∀ i : Fin ar.size, ar[i] < 2^(tri 7))
    {bits : ℕ} {B : List (Bundle gate)} {v : ℤ × ℕ} (h : partialPack bits js ks B = v) :
    Certified gate bits arr v := by
  refine ⟨entries js ks B,(pack_entries _ _ _ _).trans h,fun G tf high no => ?_⟩
  clear h
  rw [entries,eval_flatMap]
  induction B with
  | nil => exact le_rfl
  | cons q qs ih =>
    apply add_nonneg _ ih
    dsimp only
    rw [symroute_eq h₇ h₈ bound G tf q.1]
    exact weighted_nonneg G high no _ _

lemma pair_cert {ar arr js ks : Array ℕ} (h₇ : Jumps 6 cr6 ar js) (h₈ : Jumps 7 ar arr ks)
    (bound : ∀ i : Fin ar.size, ar[i] < 2^(tri 7))
    (r : ℕ) {c : ℕ} {ps g : Array ℕ} {w : ScaleData} {D : List RootAct} {K : List Key}
    (hk : keyOK c g w = true) (hg : gramOK g w = true)
    (hd : D.all (checkAct r c g.size w) = true)
    (he : (K.flatMap (orbitKeys D)).Perm (keyList c))
    (ho : K.all (orbitOK D) = true) (hf : K.all (fits r c ps) = true)
    {bits : ℕ} {v : ℤ × ℕ} (h : flagPack bits js ks c ps g D K = v) :
    Certified gate bits arr v := by
  refine ⟨K.flatMap (flagRows js ks c ps g D),(flagPack_eq _ _ _ _ _ _ _ _).trans h,
    fun G tf _ _ => ?_⟩
  have b : 0 ≤ evalCounts (bill G r c g) (K.flatMap (orbitKeys D)) :=
    (bill_keys G r c g w hk hg).trans (le_of_eq (he.map _).sum_eq.symm)
  rw [eval_flatMap] at b ⊢
  apply b.trans
  apply le_of_eq
  apply congrArg List.sum
  refine List.map_congr_left fun k hmem => ?_
  rw [orbit_bill G r c g w hk hg D hd k (List.all_eq_true.mp ho k hmem)]
  exact (flag_sum h₇ h₈ bound G tf r c ps g D k (List.all_eq_true.mp hf k hmem)).symm

lemma conclude {arr : Array ℕ} {bits : ℕ} {v : ℤ × ℕ}
    (cover : ∀ A : Mat 8, Good A → ∃ i : Fin arr.size, Reindex A (colex 8 arr[i]))
    (cert : Certified gate bits arr v) (ok : packCheck bits arr.size v = true) :
    Solves gate := by
  intro G tf high no
  obtain ⟨L,rfl,good⟩ := cert
  have neg := pack_negative ok (freq G arr)
    (fun i hi => by rw [freq,if_pos hi]; exact Int.natCast_nonneg _)
    (fun i hi => if_neg (not_lt.mpr hi))
    (by
      obtain ⟨i,hi⟩ := copies_pos G tf arr cover
      exact ⟨i.val,by simpa only [freq,if_pos i.isLt,getElem!_pos arr i.val i.isLt,
        Fin.getElem_fin] using hi⟩)
  exact (not_lt_of_ge (good G tf high no) neg)

end E23Certificate

namespace E23Certificate
variable {gate : ℤ → Prop}

/-- Concatenating lists of roots adds their signed coefficient vectors. -/
lemma add_verified {bits : ℕ} {a b : List (Bundle gate)} {u v : ℤ × ℕ}
    (hu : partialPack bits cj7 cj8 a = u) (hv : partialPack bits cj7 cj8 b = v) :
    partialPack bits cj7 cj8 (a ++ b) = packAdd u v := by
  rw [← pack_entries, ← hu, ← hv, ← pack_entries, ← pack_entries]
  simp only [entries,List.flatMap_append,pack_append]

/-
The two cut masks encode the colors on the six roots and on the 64
possible neighbor sets, low bit first. For a square, each consecutive
eleven-bit field encodes the value plus 1024. Each list item has a natural
multiplier. The checks are split to bound the space used by the kernel.
-/
/- Exact integer certificate for m = 90 (edges G = 180), bits = 62 -/
/- Verified across all 410 triangle-free 8-vertex types: max_t cert[t] = -4189422436 < 0, min_t = -117540064661426 -/
/- Active terms: 195 6-root rules across 38 roots + 18 r4=32 factors, 17 r4=48 factors -/

namespace AtNinety

def atNinety (m : ℤ) := m = 180

def group0 : List (Bundle atNinety) := [
  (⟨0, by decide +kernel⟩, [
  (1424843382,.density (fun _ h => h)),
  (6279498770,.cut (fun u => fastBit 0 u) (fastBit 0xfffffffefffefee8)),
  (1083,.square (sqDigit 0x350a594b41952d0660ccaa52d0660ccaa8332aa5543352d0660ccaa8332aa554338332aa554339550ce19bd152d0660ccaa8332aa554338332aa554339550ce19bd18332aa554339550ce19bd19550ce19bd1866f45e8bad)),
  (325,.square (sqDigit 0x800fea0c4005d901a02cbf9a2ff1fdb598030da10423c88fd1fa2477f4c918731b7e06f8d41c150aa5d40c2a3dd02e0557b8219632163280d3ca6e4d9b736baccbd27fef81e53d094f29a483ef682d319bc1681affa00c00))]),
  (⟨1, by decide +kernel⟩, [
  (1978351712,.lower 180 (fun _ h => le_of_eq (Eq.symm h))),
  (36749025574,.cut (fun u => fastBit 0 u) (fastBit 0xfffefffefee8)),
  (37959,.square (sqDigit 0x80100200400801002004008010020040080100200400562f61ec3f07b0fc1f830c7b0fc1f830c7e0c318630a562f61ec3f07b0fc1f830c7b0fc1f830c7e0c318630aa1775aeb4aebad2ba57482bad2ba5748295d20a41658)),
  (3139,.square (sqDigit 0x80100200400801002004008010020040080100200400800fbdc34de8c4e02133ff852f6a403fe64500a00400800fbdc34de8c4e02133ff852f6a403fe64500a00400800ea8d452fbc4d461a407998f3257c105a2fb1fec00)),
  (1085,.square (sqDigit 0x80100200400801002004008010020040080100200400cb179af34fbbcd3ee7dbb1bcd3ee7dbb19f6ec5d8b6ccb179af34fbbcd3ee7dbb1bcd3ee7dbb19f6ec5d8b6c54b8a714bcdc52f35e6aafc52f35e6aaf79aabd579c7)),
  (210,.square (sqDigit 0x801002004008010020040080100200400801002004005a4a0d419eb5067acf59a85067acf59a83d66a0d41cea5d5f6bee15afb8570ae58afb8570ae58c2b9632c63280100200400801002004008010020040080100200400)),
  (573,.square (sqDigit 0x801002004008010020040080100200400801002004005f8f9df3c167cf05a0b4a07cf05a0b4a082d2825046d5f8f9df3c167cf05a0b4a07cf05a0b4a082d2825046d8ab13626d9789b65ecbbab89b65ecbbabb2eeadd59a8)),
  (124,.square (sqDigit 0x80100200400801002004008010020040080100200400b9484d09e204278831036e4278831036ec40db9b71a8b9484d09e204278831036e4278831036ec40db9b71a8822d89b144f6c513e27d386c513e27d3889f4e29c238))]),
  (⟨2, by decide +kernel⟩, [
  (64597893494,.lower 180 (fun _ h => le_of_eq (Eq.symm h))),
  (45239046,.cut (fun u => fastBit 16 u) (fastBit 0xfffe80ffe8)),
  (34256585133,.cut (fun u => fastBit 0 u) (fastBit 0xfefffefee8)),
  (5524044895,.cut (fun u => fastBit 24 u) (fastBit 0xff80e8e8fe)),
  (4457,.square (sqDigit 0x801002004008010020040080100200400801002004008010020040080100200400b514d29a449a6912624befb3135a6b2db9acb6d6d9cccb129652b6394ad8db1a9fcb129652b6394ad8db1a9f3b95f2be3cdaf8f35e6b9e))]),
  (⟨3, by decide +kernel⟩, [
  (14645105577,.density (fun _ h => h)),
  (9376,.square (sqDigit 0x80100200400801002004008010020040080100200400801002004008010020040080100200400940c29853e23b7322643fc5cb1ee3dbb45cb1ee3dbb485f27e4fc315cb1ee3dbb485f27e4fc3185f27e4fc31cb0f65ecc58))]),
  (⟨4, by decide +kernel⟩, [
  (3260216084,.density (fun _ h => h)),
  (5044345198,.cut (fun u => fastBit 30 u) (fastBit 0x3022a2aaa)),
  (16859528,.cut (fun u => fastBit 30 u) (fastBit 0x3022a2aab))]),
  (⟨5, by decide +kernel⟩, [
  (6305711528,.density (fun _ h => h)),
  (75803,.square (sqDigit 0x80100200400801002004008010020040080100200400801002004008010020040080100200400801002006586cad0da1b31686cc598ba1686cc598ba1662e85d0bed686cc598ba1662e85d0bed662e85d0bed742fb5f6ba3))]),
  (⟨6, by decide +kernel⟩, [
  (17293046449,.lower 180 (fun _ h => le_of_eq (Eq.symm h))),
  (113582442358,.cut (fun u => fastBit 0 u) (fastBit 0x3030200fefee8)),
  (1086,.square (sqDigit 0x801002004008010020040080100200400801001ef34d80100200400801001ef34d801002004008010019b3398010020040080100200400b9d4c6664349990d209371b9d4c6664349990d209371cb15aa52bc694af19ffac1)),
  (5255,.square (sqDigit 0x80100200400801002004008010020040080100200400801002004008010020040080100200400801002004008010020040080100200400801000d4568cb0a62004008010032c2983515a2004008010020040080100200400)),
  (1013,.square (sqDigit 0x8010020040080100200400801002004008010020eb6e801002004008010020eb6e80100200400801001ad6588010020040080100200400829281b9cc56e7316ed200829281b9cc56e7316ed2006c53696e2c85b8b22c5526))]),
  (⟨7, by decide +kernel⟩, [
  (14686264039,.density (fun _ h => h)),
  (146879869,.cut (fun u => fastBit 21 u) (fastBit 0x101004ccd4c)),
  (3513084834,.cut (fun u => fastBit 15 u) (fastBit 0x101007f0000)),
  (17510,.square (sqDigit 0x8010020040080100200400801002004008010020040080100200400801002005048010020040080100200420801002004008010020040067abed7da8a5f6a294525b9ed43a8751ba1d46e8dccecb111e23c0288f00a01411))])]
def value0 : ℤ × ℕ := (-0x50766b703400008d1cfdfb97ffffd9d2d8cb685cffffb00e25b16786fffffffffffffffffffbca3db20bc88ffffd8e1c1c9cb5bfff6d1b325c3306fffe567fee543df3fff1cc723c6c61bffff1c9e9d0b72180000e51377b7eb4000058b3d582ad57ffeeb5213405e650000a87bd7d63a1800003dbe31a4ddc000039310c2b4b87ffff002b1d9838cfffffffffffffffffffb482a998846c00000f594f37b694000191f8c282af300000bf894b29b9c0002bc3489c285500007fbccf1e4e640000a51d287eaa60000093201a6ac1bfffd134f66fd346ffff72a3bdbd87e7ffff0d273e89a02ffffae910ea1143bfffffffffffffffffff30a9400b8f600002e58652f84940000609f3679dfb7fffff47aba25350000019506e735d5c0000000000000000000258918d702a8000197be0605da9fffd014c8d805377fffa56752491fc9fff9e20847c807c7fff12f23dc184a40000c205e103a68800063d89ad241edfffd66f28d6a7fc7ffe090b9f7e30e7ffff073a75693cb7fff7ae0fd969adefffe2739385d39dbfff384ad26cc43bfffb55fdc3c06a580013d6d0970b80bfffe2ae5cbc748cbfff9de4f5918627fffbcfdf9695a1e80002ea038a870950000000000000000000a18d05cc639c0003416b0f743957ffff1a3fd8d065200005b215d6b37e80002d8f263f75080000bfcf21954d0000006325fdb415300000000000000000002769733c7cfc0000b6f1d56815e8000152ba685b13e00002fd79973c1780003699790a144a0000e59da1444aa400016c8575acdfa0000b63c98fdd42000017fbc621225800007ab654dcd1840003fecb5a817480000ef11c680a95000008850c509386ffffd827ad213a0bfffbce20b88d3e9ffff9d6ee9eb8e53fffddee4eca525600017d524d2c669ffffb376e81445f20000674b0bc4a498000037e122908e2000253f3fe3506c00004dee10a4a701fffe8a04f37428c80001d2d04ea2e45ffff7bc659ec479000014e5a5d24affffffca6d5288e8100006389fa59241a0000fc6a8911d0a8000c4b4cb882d0e0005a817c31f16f0000a8e81c6db32700013a00f6f3ba8bffff6f442d9a6d000001097f74df2500000000000000000000b5b5181135d80002ab559a5d81100014599827a869400000000000000000005fe7dbc0f4e7ffff2db46d737aa00005f1ed31f96d400016c88bb49ade0001128ec9add74c0001d39e50d62c800000000000000000000bae8eca8b20000080ca2da0ea70000a581e21379680001d5aa0efd48d000071a8b727455e0002f96ad16acae00007648ce574da40003588547871c5ffff6de31da518affffc9ea38e76a62000000000000000000000000000000000001d80afed35d60001303f0d38190ffffcdc4a4dbbb280000155b3862a0800003a8bb35dfe6800013be51932e1f800053e0d91dcbab00005cd667079427fff8bf16815681cfffed65d258b7a4800000000000000000000000000000000000000000000000000bfcd9d35d85000081554a91a11c00002d8e3ce2c9d00000000000000000000000000000000000000000000000000000000000000000000000000000000002ff7a7c3ba58000162ae9cff99c00009418f40869900005b7db23dffa2000008ca0db4d793ffffcaebcab938b000000553a2ca51bfffff8c3aa8e487000000b861b5f19fffffd41dae062ebffffd86ae7a31970000006408653e53ffffee8d1c462827fffffb0ea5b3c43fffff856f69705effffff3368d9e66400000ea45d99f1f0000092785117d7c00001175bd1f08800001035b004f4c80000012170cd352c0001c9dd3f0792cffff4dc6c65affa8000129a5b4905edfffff9ded5d2a2b7ffffb30b244dd17ffffcbc1adc2faf800003f67a249cb1ffff8cb55461aa400005265da15a5aa0001652315df4b2ffffb39a7e147459ffffff26ec83204fffffd71d7034a4bffffcd893084d9cfffffccffde51c97ffffeb8eb81a525ffff6da408c6a8cbffffee82fa508927ffff878fed197d400003f558ac8ff580001faaf8552cb00000b63491d9565000016e5164de32400017f0180203ffffffd638c721d345fffd3246e9482190000195e3a94831dfffffd23a70d2c68000d376e3147598000191a5013cc727ffffdb9513c7bcfffffef71be9bf3ffffff4b2a849553c00001297f6986807ffff7b8df4df9ffffffd62298783dcffffffffffffffffffffeb114c3c1ee800023226d55972e0001bea3c591c690000cbdc5d30e1a3ffffe09095f57f680014f05644eec1c00012d7ce6270f9c000e010d44dedf400014e36655231d3ffff16d9aaab11c000044af31754aa3ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffca81065379fffff5f73266403000000c2e90dd0bfffffbb3fd4504fe7ffffa1fd0496f77ffffe8d430b30ad0000000fcb03ceafffffec1a2a231ca7fffe5f458285f7bffffc14b8459e92000026b7f09b80f5fffff3f2b373f2d0000094b006c49d700000f3d591558e8000336b93573ab20000d26e419e32f7fff672af704dcc80001101b2106a6efffffad610cb4b2bffffd9859226e8bffffec3ba9d36f27fffd9e3e2fd9a6bffff2f423c039e980001e6cda66e2d500001abf7e9d9506000221e3204d9d580012cf226c02a37fffc474fd9aa717000009ba8da373e600011c80007f1678000d3b456211c680000b2918aefa597ffffb09edfa4eca0001135a3338da87fffffa38bb464d7ffffffffffffffffffffffffffffffffffff0d754104277fffffffffffffffffffc140f91e091ffff9bb20fcdf2c9ffffe339c9c1d80ffff937cb05a479bfffe83b4773e7f67ffff9f7f0abf95a000047f707375ec00001ac3357559e40003797e0b701a000002a8f0188afca00002e7d76197c180000ab2d561272200000d15f1ac75f7ffffba1e632363c0001d899687a96d000060e250eef0df00002f26297ef750000bb672ff9583e0000a9a696f669dfffff199e1abdb480001549790808b60000d93e28e351c00000ed5892b848a80001318c62f6cb6fffffd182f8de35fffffbfed90fb057ffffebdc9ec2d987fff0a174c4144fc000019528bb832c7fff850aebc71b57ffffea6de2a22077ffff6de826913dc00002d8c16efa2b000016e5164de323fffd31c06aa41e0000013388ce7ad7000000000000000000002d8d24765593fffe98f0c2f4e20000016a5a8dac7240000c062d24d1300000191f7f7363fc00000000000000000002ff3cf64c0440000bfd2c1c77c500000c9421ae1de400000000000000000002d6acbb0b8c00000b624a2c147700004546eb86063800017f909935f6d00002ff0088d20ec00012b4a573315d7ffffb39b52aeac7fffff8b216e04e3ffffffffffffffffffffffffffffffffffffc590b70272000007b30087fdf300000e5c5aeb61a200007aae3a76ac2000012ad310b45fc000006c384b6f31400006130fb7ae820000004af1c9ddb800049b13a5ad24100008fc5fef04c380008ab59164942c0000f9133a0f18b7ffffffffffffffffffffffffffffffffffff3ce72338d3fffff0b935aeb22000010808530d71dffffd3fe61a58fefffefd503a38b1040000000000000000000069fec5939ee00008404f5496d0000018a955f2a8ac000040bf1a0aa4b00000f139799776c00007412e90ee577ffff2a2fc83b85800001adfc3948c6800009ae3591be2a00014f554d89b6500008108b785ea9800002ef765b50be80003ef7f5ffadfb00000f544582e6fc0003b0b266652a800001eb2019277a7fffff4def6ae477ffffd9ade06efff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010702f4706e9fffe22867a0839b000026fd3cbad22c000064a8e9f8e520000970ad2278a38000094368f7fa6a00004efb987093340000818ff974dca800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005b03b3fb2f400005fddd7700aa00000c951f613ef800002505a8b5dfbffffb317c647d91c00002f7a39200cb00000000000000000000a787cf0fc808000021ee387661f000000393237f4b8000001047943667,45895779945350068)

def group1 : List (Bundle atNinety) := [
  (⟨8, by decide +kernel⟩, [
  (7247183050,.lower 180 (fun _ h => le_of_eq (Eq.symm h))),
  (55131826392,.cut (fun u => fastBit 23 u) (fastBit 0x1010100007f00)),
  (1016316,.square (sqDigit 0x8010020040080100200400801002004008010020065880100200400801002001a8801002004008010020040080100200400801002004007371be37d598df566acc7d8cae45c8aa7722a9d53b838010020040080100200400)),
  (760849,.square (sqDigit 0x801002004008010020040080100200400801002002a280100200400801002002a280100200400801002006588010020040080100200400906e85d0bc8742f21e42d1906e85d0bc8742f21e42d1426fe5fcd507f3542a84e5)),
  (17442,.square (sqDigit 0x801002004008010020040080100200400801002004c980100200400801002004c980100200400801002003618010020040080100200400678f21e439a790e69cd49f678f21e439a790e69cd49f3510ee1dc24877092123c3)),
  (4896,.square (sqDigit 0x80100200400801002004008010020040080100200218801002004008010020021880100200400801002002ee80100200400801002004003e709612c4b84b12e25d673e709612c4b84b12e25d6797d20a414b69052da5b658))]),
  (⟨9, by decide +kernel⟩, [
  (205433222209,.lower 180 (fun _ h => le_of_eq (Eq.symm h))),
  (80614188,.cut (fun u => fastBit 23 u) (fastBit 0xf0700001701)),
  (6436050870,.cut (fun u => fastBit 12 u) (fastBit 0xe0f00ef088e)),
  (11344,.square (sqDigit 0x8010020040080100200400801002004008010020040080100200400c1f2ea5d51580100200400b0144a8965880100200400801002004003e2d19a32eb500bb9771a8801002004005c0b3d67c24a414c698bdc80100200400))]),
  (⟨10, by decide +kernel⟩, [
  (96727806131,.density (fun _ h => h)),
  (10148904753,.cut (fun u => fastBit 18 u) (fastBit 0x30300b0f2f0)),
  (15382201740,.cut (fun u => fastBit 14 u) (fastBit 0x30300bf0002)),
  (51106,.square (sqDigit 0x80100200400801002004008010020040080100200400801002004008010026dd4b801002004008010020fc5480100200400801002004005626a18333060ccc1e6418794e8624485891216df5744b6975aa3b46a8ed246c69))]),
  (⟨11, by decide +kernel⟩, [
  (6815106102,.lower 180 (fun _ h => le_of_eq (Eq.symm h))),
  (56985165741,.cut (fun u => fastBit 0 u) (fastBit 0xf0f0e00fefee8)),
  (3625,.square (sqDigit 0x8010020040080100200400801002004005b6ae55ca8c80100200400ad965acb5ce801002004008830c21842380100200400801002004005289a93523235090520abaa4b51ea3d74cb16fedfd4677ef41e83dd80100200400)),
  (608,.square (sqDigit 0x801002004008010020040080100200400bbee49c94b28010020040035b22644b23801002004008250d61abbf8010020040080100200400ca6dddbbcdd6b88650ce584431ba3734e94979ef39a87dcf2de5c4180100200400)),
  (520,.square (sqDigit 0x8010020040080100200400801002004003f142a853d9801002004003f142a853d980100200400cb08f91f55980100200400801002004003f142a853d9cb08f91f5593f142a853d9cb08f91f559cb08f91f559ad07f8ff548)),
  (1542,.square (sqDigit 0x80100200400801002004008010020040080100200400801002004008010020040080100200400664d39a765880100200400801002004008010020040099d2ca591a88010020040099d2ca591a8664d39a765880100200400))]),
  (⟨12, by decide +kernel⟩, [
  (56649161751,.lower 180 (fun _ h => le_of_eq (Eq.symm h))),
  (4657,.square (sqDigit 0x80100200400801002004008010020040080170d1ec008010020040080100200400801002004008017fd00c008010020040080100200400801002004008017fd00c0080170d1ec008017fd00c008017fd00c00801960d4400)),
  (3405,.square (sqDigit 0x8010020040080100200400801002004007626a0d45ad80100200400801002004008010020040035d1662ce2b80100200400801002004008010020040035d1662ce2b89f9632c253ca4e9dd39d5ca4e9dd39d580100200400)),
  (1320,.square (sqDigit 0x8010020040080100200400801002004004bcf59eb658801002004008010020040080100200400a769b9374ae801002004008010020040080100200400a769b9374ae4bcf59eb658a769b9374aea769b9374ae9df90f21ced))]),
  (⟨13, by decide +kernel⟩, [
  (99768170800,.density (fun _ h => h)),
  (27862224,.cut (fun u => fastBit 15 u) (fastBit 0x3001300070001)),
  (52011518779,.cut (fun u => fastBit 27 u) (fastBit 0x33000000ff)),
  (33871,.square (sqDigit 0x801002004008010020040080100200400801002c6dd58010020040080100200400801001f4c40801002915288010020040080100200400801002004007d31029152843c6a1743055d0c15ddbe84aa9397f3885fce224dc6e)),
  (6330,.square (sqDigit 0x801002004008010020040080100200400801002494ab8010020040080100200400801001dcc218010025330280100200400801002004008010020040077308653302cb10e66152398548e0e56b4face8dfb4c37ed31352d8)),
  (10723,.square (sqDigit 0x801002004008010020040080100200400801001d249e801002004008010020040080100297536801001a431e801002004008010020040080100200400a5d4d9a431e6c10623646a8d91a99abb069a6a23fcdd8ff3764c2f0))]),
  (⟨14, by decide +kernel⟩, [
  (75080534125,.density (fun _ h => h)),
  (117388296,.cut (fun u => fastBit 15 u) (fastBit 0x3000300070001)),
  (32935604929,.cut (fun u => fastBit 12 u) (fastBit 0x30003000e8ccc))]),
  (⟨15, by decide +kernel⟩, [
  (38668642429,.density (fun _ h => h)),
  (52153192,.cut (fun u => fastBit 15 u) (fastBit 0x1000500030001)),
  (124680022,.cut (fun u => fastBit 21 u) (fastBit 0x100050000df04)),
  (25287,.square (sqDigit 0x801002004008010020040080100200400801002001c4801002004008010020040080100200400800f4a00250801002004008010020040080100200400801001e9250c21596b2d85cb148e91bb4cb148e91bb4a5500e01b20)),
  (25470,.square (sqDigit 0x80100200400801002004008010020040080100200400801002004008010020040080100200400801002004008010020040080100200400801002004008010020040080100200400cb14f69edbd350b0d61a4380100200400)),
  (4999,.square (sqDigit 0x80100200400801002004008010020040080100200400801002004008010020040080100200400801962005d8801002004008010020040080100200400801000d42288011e5c3c00801009ff400801009ff400800f3a19400))])]
def value1 : ℤ × ℕ := (-0xbfadaee5d0c0002086645022e580006537dacf3b05fffc8d4ce584cfe3ffffffffffffffffffffffffffffffffffe01d0ec10b8800006bbfc568638ffff7ed1d85685e40000facc8a8d72080001fe00f16c01c00005091ef6715480006cff93d47cc400014054385c21f000001c5fdb651a9ffffed9dadf63bc800001574562769fffffe1fe4eb01bec0007183e51ba697ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffec567e7f8d3000009daaa856c21fffffffffffffffffffeba949e70c96000113f1d0ca0e800001b99f6c4492e0000000000000000000020d5b9c2929ffff97fa122b4f180004c1fed63d9d200026d4f09ef2e7000008dc4b2d88bc000000000000000000010122b36c004000000000000000000047b81bb6ee95fffd3fd0b7512e17fff6af745b7ca4bfffcd8402a5f11c7fffff62d992ee220000606826e8bf180001a2a9d9b58f5fffdedd34c5e5207fffb5c5c959013afffd33faf10bda37fff4a08b103baae0001ab64d1cc70bffff3b30873acf51fffe9d6bd6df1d180009f09cc013176000215fc453ba02ffffba7eab1392760001a060bfa23a4bffff55dc917b9d800005f49efc727d80001aa8b4ce126400019c286606427000020ce85808aa9fffefac8a65cdfc800181912a8aed45fffcc67a9f4118300000000000000000000be726802a15000000000000000000009e76a3b76390000064d9f66e5a00000b44b75e2edb0000298b6fb88db3ffffa6c908ccd8680006b57ea08b82a0000b0350184d8a000042003c626767fffff2801792acfffffeff92277564bffff83a3f914f0a3fffeb50810efc57fffe6bb15d4d8af800051ffcf293c49000052b2a9b7841ffffe5dbd90e6c1c0001daf3bb124788000827fc6fd004600000000000000000001d1e3d00022bfffa388493568b87fff69552313f501fffd5d6ef5fb266ffffe6e4890b608e0000cda4a64ae60000029fdf2acbe81fffe0590401657d80001cc63e91ffd8000118efecd8c66ffffa79380850c15fffc59ab2a924d0ffff4f1cd537d6200001f4ee66b01a3ffffad90f6855d83fffffaf94ae4b957ffff85f538073cbffffdaf913ac6430000004de6e03c3dffff84b7697a3498000020db6cec5d200009aa05548b7b8000166c53046dde00000fecc01485f7fffc0569dbc052e00004683ce71d7700000b0c09f2ccdc0003969ca96e06dfffffcfe5d2c1b59fffd83c4b2829bb7fffaa71faea31edffff37b210a58af00004e13e3db87ba000136498df9c8a0000707328141db6000133793f92637ffffe172162a9a53ffffb67eda349938000ba5978f1f216000207a41f4c17d7fffb2144ef5b60ffffe7bcd4463e417fffdb6a73ef685dffffd7fa05d32d7800023e3c222408400000fafdaf8d780000a88ee5b19a33fffda2252522a7180007b5d9fff4f6400039dfefd229427ffff5ec25d3e08000005025b469fbb80000dc9bf75af0e00037054c62d1c90001017481c5b19800000e2ae0830bfbfffcb6fa4ab5a6e00000dbdf012e8b000010cbe5ebdb25ffff99097ae154900001acdcfc74c13fffe3994bc3ecdd3fffc8b16f6efcdc00036d92c04b76a400008736976269100004f30fa52cbb80000393e1d1cf900000000000000000000000000000000000000000000000000000000000000000004d3362f074e000022dfab0a9c2fffff15ee1ee948d000038051e559f20fffec98a622e5fc7fffe6a7717d2c9600000000000000000005702b31b9b7c0000c2abab1a5990000755d8a1ba857fffb79ecb88f8d77fff717664b6728fffff353da80dceb7ffece47218f99b400008dcc32ea4bd00001224ee05a36bffffffffffffffffffff7ebdb7312da0001f3dcb2379ec7fffbc259e91264000034d65eb516bffffff16b57918bb3fffffffffffffffffffe586d6bc3e63ffff2c7f7394dc2000020fff11f3516000023dd537482f40006de0d4c23b8c000111d366a8dd600001bf7735dba17fffc6feef218f3cffffd85ba2550bb5fffbd4295a196507fffd40b61099ab0fffebfc442da9e5ffff87f6ffea102400057b31816791f800061557362e2c80004a9ed0a69b2bffff91fb527846640002d61e62e5d478000246b5bfdfa500000c106b30fb1b000041b7233ed9cbfffdd29ff1f188c80001fc863f8ba880004081b45d3da88000c3407369eb840000938a58702467fffb36e86eff909fffea6d461b3870ffff56c3f97ca4000000098bea2dd218001b5a606f74323fffbe5752133b9affff3ba373a2853e000311d93656d687ffea401ce63d726ffffffffffffffffffffbac3f8fbca5ffffe8dd792614780000bac8b7121f700003578e53875180013ce26bad82240001dffaa67c3110000000000000000000051accbaba4f000026187f8db840000098880f2e883000072e97287461c00005c5f6510a93c00022bd47efa233fffe4788e22c68f00004a47fb243d9f00026bd3aaa57057ffe3b9ad86075dbfffd2bf097e9391ffff3fd70f739d4dfffff1d792f17a67fffd5d365836eedfff9c654adc71f7fffe1c465462741ffffaaab3959eff400004efce0077afc0000e36077c28cb8000b486d42bca700001b73e725ef270000e8252804b973fff8d35d6531393fffed8598ddb2a05fffb3c61b1a0abefffdcc2acd9d2f7a000029657d96993bfffff2522f17c1dfffe6be9c42d1d3ffff64fda005d509fffe9ab087a2f6d800020a3d87555e40001f39f3a42346800000000000000000006bb65f78dc4800030d4b166b69600000fd658e2860800039cf56c1998e000103a22efffe100008c64f936e0ddffffb37b0ad516480003725b4bbe08c0000bcea416b80bffffe044fb5540680000626210af3d1000014bff62b53a20002680cbb7d42c80005dcbc8afa71cffffac4eb50fa757fffdc79c9732d6200006379f7ed0877ffffb1495be2a1bffffd3425a0622680009fb38c74d9c7ffffd24b3a5d0feffffa6dcfe6374c8000237cc5db4f50000021a39688c70100010193582b8f4ffffbfdaa6ee17100001aad264d0039800001f71107866ffffffb27a49a50e8000012fdf5e996c0001b5d6d8308517fff35ddb23c849e000045d0c2b19f880004c8ef4fd0d240000eb52be94b18bffdcf84192b88ba0002293f156049f7fffbb84afae5a8600034a403953e130001e9b54ccbc2fa0000aab01f87a440000a44935b8bbf60006d4146db8caa7fffcb31ede0e5580001f0b779f8612000051dd5b20cdfc0000a65cf54e36d80007a3bc4491c87ffff7746c6b841180002535febb363400005e479472a0c00004da6f7f3774ffffe432cde1981f7ffe6907864000880000bf2f681e2c87fff79618e930ce400010c0d4c51312bffff03b45c63b3e00009b62c97132600004491bde57b7b0000ca4349e08a17ffffcb25e08babd0004acc8786bc86000004e7ef69191e0000069d884ac198000e24eb97a23920000237b90c41f34000389edf6f88000004fad5d471fa57fffccd8cd402777ffffdca44dac75fc0011d9b71fca15cffff3193f95b82580000000000000000000000000000000000035f6083d1c2000070dfd7bc12d800072f4d19ca09200007c27982f4d380010c5349ac1075ffffffffffffffffffff913f7ea7c77fffec6c45ecfb38ffff88287546ea3a000032ec98fed9200002e79fef6763dfffebdaf4ab4ef3ffff8a4d00ceef4dffffa242f074d207fff81703390109bfffdb0aaaa0f9dd3ffffa720dfaaf86ffffc83f1ed841ebfffe8397b3a0bd9000047a6a88b8b37fffd9f3a1f758f3ffffe69221aff3a80000c45fcb70b240000d9ff0857ef3fffffffffffffffffffff7fd88b1496ffffff5094abb6e7ffffeb01377845ffffff5232dd10348fffff0663bd54b3fffffa82f0f8e78bffffe1645e132c4ffffc3514a6af60e0000429dbe145c33ffffe8cdda1cdf5fffeec79d8cabac7fffd3949e1717c000005393e31412080009b7448bcc1ac0000e78ad2436800000b8c93a462f49fffffffffffffffffffffffffffffffffff9569538c468ffffe7b0fc2c53cfffff26f71eee79bffffe57223b37eedfffee38e01f3242bfffbe00a0c1566dfffff0b6254322efffff31d18ab1479fffffffffffffffffffffffffffffffffff7528dc6eb08fffff58f0fa90e68000079b6881b2217fffea708cad390affffb608e73a68e7fffb0d86c618aa9fffffffffffffffffffe25795b831fbffff67dc51a1949ffffedc30730cd100000225c748a469000004f1dfb6dfa7fffffebaf39d5ca400005d99e284c8fffff974ed21e1393fffec58b82faa2d000043cdb10de2b0000ce67ef98ed860000ecfd6676ff6000002be16f34efc00000000000000000000000000000000000000000000000000000000000000,90739655648711466)

def group2 : List (Bundle atNinety) := [
  (⟨16, by decide +kernel⟩, [
  (17853619115,.lower 180 (fun _ h => le_of_eq (Eq.symm h))),
  (331845908,.cut (fun u => fastBit 15 u) (fastBit 0x3000300030001)),
  (7073219802,.cut (fun u => fastBit 6 u) (fastBit 0x300030002bf02)),
  (99465339,.cut (fun u => fastBit 14 u) (fastBit 0x3000300032aaa)),
  (896431542,.cut (fun u => fastBit 14 u) (fastBit 0x3000300022aaa)),
  (2067006,.square (sqDigit 0x8010020040080100200400801002004008010014dbe0801002004008010020040080100200400801001dc545801002004008010020040080100200400801001dc545350941a3c8568f21593bd468f21593bd464ef5288d35)),
  (20050,.square (sqDigit 0x801002004008010020040080100200400801001544d5801002004008010020040080100200400801001d3bd1801002004008010020040080100200400801001d3bd19ace85f640c7d9031964b57d9031964b56592d4d444b)),
  (17880,.square (sqDigit 0x801002004008010020040080100200400801002004008010020040080100200400801002004008010020040080100200400801002004008010020040080100200400801002ecd2e350a05e2ba78ff1468b5a464aad600400)),
  (1910,.square (sqDigit 0x801002004008010020040080100200400801001bee588010020040080100200400801002004008010013f5a78010020040080100200400801002004008010013f5a79930b28dcc1a373064726aa373064726a91c9a9b2345))]),
  (⟨17, by decide +kernel⟩, [
  (112010147594,.density (fun _ h => h)),
  (103172719,.cut (fun u => fastBit 19 u) (fastBit 0x11110000f550)),
  (28185949,.cut (fun u => fastBit 18 u) (fastBit 0x11110002baaa)),
  (27635614406,.cut (fun u => fastBit 31 u) (fastBit 0x1110000000f))]),
  (⟨18, by decide +kernel⟩, [
  (33653508614,.density (fun _ h => h)),
  (123093249,.cut (fun u => fastBit 15 u) (fastBit 0x1011100070001)),
  (49588467845,.cut (fun u => fastBit 0 u) (fastBit 0x11110000efee8)),
  (2195455,.square (sqDigit 0x80100200400801002004008010020040080100200440801002002ee801002004b4801002004b48010020041b8010020040080100200400801002004005dd2d25a41bcb0d85b0c936c2c198348e6c2c198348e92723a47355)),
  (1943403,.square (sqDigit 0x801002004008010020040080100200400801002001a8801002004b9801002003f3801002003f380100200387801002004008010020040080100200400972fcdf9b87b9b41a834b0a0d1322644ca0d1322644c96113226365)),
  (607725,.square (sqDigit 0x80100200400801002004008010020040080100200400801002002cc801002003ce801002003ce80100200473801002004008010020040080100200400a690ca1938d800ec5d8e5889f002003ad89f002003ad35114e29c00)),
  (368422,.square (sqDigit 0x8010020040080100200400801002004008010020040080100200400801002004f28010020030e801002004008010020040080100200400801002004008014317a40080140d7ec009d4e1a0361e62cfea3d1e2801960d4400))]),
  (⟨19, by decide +kernel⟩, [
  (188984510715,.density (fun _ h => h)),
  (299908282,.cut (fun u => fastBit 15 u) (fastBit 0x1001100070001)),
  (359577432,.cut (fun u => fastBit 19 u) (fastBit 0x100110000f700)),
  (227138570,.cut (fun u => fastBit 27 u) (fastBit 0x11000000ff)),
  (17644,.square (sqDigit 0x801002004008010020040080100200400801002004a580100200400801002004008010020046e801002003f38010020040080100200400801002004005f33ee7dba18eed4da9d9f9f8f61ec47581eb496944e350df1be378)),
  (27455,.square (sqDigit 0x801002004008010020040080100200400801002005ed8010020040080100200400801002002ef8010020046f801002004008010020040080100200400bb54628c4b96a0cf19e315c332ba5733578cb4d699a8b92efddfb34)),
  (9139,.square (sqDigit 0x801002004008010020040080100200400801002003578010020040080100200400801002001a8801002003248010020040080100200400801002004009273f67ecc0a32fa1f449252b23e47c7a8e2ebdd7cad86b0ee1dc43))]),
  (⟨20, by decide +kernel⟩, [
  (52808907473,.density (fun _ h => h)),
  (43022891,.cut (fun u => fastBit 15 u) (fastBit 0x1000100070001)),
  (35781748166,.cut (fun u => fastBit 13 u) (fastBit 0x10001000c4ccc)),
  (11617522678,.cut (fun u => fastBit 15 u) (fastBit 0x1000100070101))]),
  (⟨21, by decide +kernel⟩, [
  (24240008851,.density (fun _ h => h)),
  (168192187,.cut (fun u => fastBit 15 u) (fastBit 0x1000100030001)),
  (2744062565,.cut (fun u => fastBit 14 u) (fastBit 0x1000100022aaa)),
  (20033,.square (sqDigit 0x80100200400801002004008010020040080100200411801002004008010020040080100200400801002003ca80100200400801002004008010020040080100269bda35163e433a390ce8e5739090ce8e5739095ce4193bcb)),
  (33982,.square (sqDigit 0x801002004008010020040080100200400801002004008010020040080100200400801002004008010020040080100200400801002004008010020040080100200400801000d428baab351adb44a0728593b09afd6ce00400))]),
  (⟨22, by decide +kernel⟩, [
  (25424970841,.density (fun _ h => h)),
  (37139615156,.cut (fun u => fastBit 15 u) (fastBit 0x1000100010003)),
  (1446047,.square (sqDigit 0x8010020040080100200400801002004008010020040080100200400801002004008010020040080100200658801002004008010020040080100200400801002001a880100200400801002004008010020040080100200400)),
  (743718,.square (sqDigit 0x8010020040080100200400801002004008010020060a801002004008010020040080100200400801002004da801002004008010020040080100200400801002004dacb0b3566b6959ada5b4bc359ada5b4bc36d2f0de1a97)),
  (1687,.square (sqDigit 0x801002004008010020040080100200400801002001ef8010020040080100200400801002004008010020044180100200400801002004008010020040080100200441892ae15c3c0570f01e049f570f01e049f78127e4fe58))]),
  (⟨23, by decide +kernel⟩, [
  (212339531293,.density (fun _ h => h)),
  (261454331,.cut (fun u => fastBit 11 u) (fastBit 0x11001100110011)),
  (150019104457,.cut (fun u => fastBit 7 u) (fastBit 0x11000100010700)),
  (140768171325,.cut (fun u => fastBit 23 u) (fastBit 0x1001100000701)),
  (72255940463,.cut (fun u => fastBit 15 u) (fastBit 0x1100010001000f)),
  (56605774140,.cut (fun u => fastBit 11 u) (fastBit 0x11001100110070)),
  (73983769629,.cut (fun u => fastBit 7 u) (fastBit 0x11000100010f00)),
  (19678,.square (sqDigit 0x8010020040080100200400801002004008010020040080100200400801002004008010020040080100200400801002004008010020040080100200400801002004008010020040080184cf6c00801960d44008018aceac00))])]
def value2 : ℤ × ℕ := (-0x4bd17b190ad200008e4224c0f6cbfffd06070075cd5fffffffffffffffffffe787e5fedd5bffff9e1f97fb756ffffc751c34963bfffffbf93ba950cc7fffb2707d308131fffebc57eb667f77ffffffffffffffffffff513483602a7fffc6f1fee8a2b6ffff45f292fc4eafffff7de9f97c27bffffe5e8abadad600000a190df11b820001dbadbc54fb77ffffffffffffffffffff0d897ed9c6bffff45bc190d18500000f4775077dc3fffe3b13961a05f0000011fafe5777000001b9fa55917dffffdc04ac1ad92ffffeec83ce8f410ffffe419a2b7ceb3fffffaf9b895ef9ffffefbd3f2f84f80001737c47f35e1ffffd82d92a21dd7ffffa1c14dca63800000000000000000000000000000000000000000000000000600d723e1769ffffde71474e0febffff6a05dc24a5fffffcff2e38a8c8c000087e596adfebfffe1f9950083d07fffffffffffffffffffd018e5289473fffe96917e45651fffee06c50e26907ffffffffffffffffffdbbc646544637fffcac8474dc959fffeaa954059e55ffff9b08db49333dfffd637809f0772000000000000000000037e3a3c60b57ffffc753673a788000021f7f051d57f7fffffffffffffffffff70ddbe216693fffffffffffffffffffffffffffffffffffffffffffffffffde629f815a757fff928c0f4396b1fffc2768a0d55c000000000000000000001dba8acad90a80006764dff6cf100002221299ceaa1c000fb2be48ee8880001159e842f01780003d1c16020fd40000e23aa250229000028b41e7da5460008e703f2938787ffff1c1d4f9199000001fb4dd011a73fffdfef484bbf03ffffdb45f128ce5bfffcfc86d8e17b8ffff1e5db8755ae3fffffffffffffffffffa55b3f8e71fbfffcc320c840007ffff8b2e2f4e97740000000000000000000063fb86312f7fffec60c499e2fbffffb6c95292df1ffffffffffffffffffff4aa2f122e6a7ffffffffffffffffffffffffffffffffffe751f656b8c9fffeae9aed3d9117ffff55221528745fffeb83b25c0f787fff4f6792e20cf1fffe960c673104effffd12968fc7667ffff0381c9bafdc3fffd9358e145640000000000000000000047820b0b2a83ffff1a99aeae4c8bfffa7a1ee895c02ffff086165c6fe580004260d35f10a40002f4a6d4952267ffff7089592a4f1ffffde3d45571767fffec257e2c6e1affffbf3acd4459e7ffffacf3ddd43f9fffe174073e441a7ffff04b1a17ab21fffef74131cb00c7fffc2b7c97040a800000000000000000012b4f8d2846effffe1b7c3c7b66300014094d37805ec0003dbee31181327fff9e1b7190ebec0000bbb47ff02fe7fffa09bad94c362000198801bbddd7800001ebc90e48abffff8a6a8660dc3ffffff61c52772adfffffffffffffffffffec863b5bc25c00000000000000000005890b33a40f5fffe578ce328615800033f42b8424ec0001c0eca8942bb7ffff01fc7805db3fffd95cdc8b12340000e9f1f62a9849fffdc017b2d12147fff5bc3d038c93e0000000000000000000101519fbb1dffffef43db7def91ffffed73f9fd215efffef2ac078f18cffffae7efa9d1a8f000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000023dbae870db8000061159a5388cffffd4cef97b9d640009d19f6ea2f4e00010dd03f98ea67fffde04eb3924ad00002d0eeb28038c0001051adc7d19d00005c1c61b1e7e80000c9cb5d372f60000ffe00b6ec867fffcb71546a98ae000026651388708bffff234777f328cffff7173b934ab3bfffe6048b994eb6ffff50d60668659ffffee7813c569dc0001ff0cc8d6514fffff50a7ea8788800018d65572e7afc00070a8ea627d290000ea62b0fe8be80000edb3a780fa3fffffffffffffffffffffbdd30bab300000b838ea8b8583fffdd8fbdef807f0001bbfddf8cfb47fff48ed2b2578edfffb4521a6fe7f97fff96ddb10908040000fc8e6b283b03fff9cc5e0b0a65bffff74e71e63a91bfffb4a6355bda2bfffefdb6484795affff7f00e2a4b6d4000056b5d625afb7fff1867fa14839efffee2d354f6026ffffe7486adc383fffffb05b25443bb000000000000000000000000000000000009c883944a82e00032f2518f78e0c000bef2df90692c0004433ff93925d80016fa2ac8e029e0005c846fa0815d0000000000000000000072cbca5f64100000ca34078dccffffe7f07d2e2560ffffffffffffffffffff9b618591c807fff98480e4b6ba1ffff1c59877944bbfff89988b2f4217fffe84a718cd0d17fffcd5c7a7229e40000000000000000000abf1878f2dc0ffff3bcecf758163fff1b8221bcd271fffcfef6703f9ec00000000000000000001579ad98d80e00006da4e419f98f0002a6b31401e6b80000b504eb0f40b0004e1d4bf85a884000c85103f49c95fffeb04b09ab47ec0002144d468e5ea00007d71aac917840003e1d34df00430002d88836dc849ffffdba4d0c98849ffffdddf3f934f78000056c908e8a36000228f85ff8d604000b32ec4129f2bffffe14ff34642dffffb2544772d33e0000000000000000000883ffc58fb980000000000000000000add659706628000214dba2c948a00010da9a8d48757ffff740552ef4c9ffffeac16fec2f55fffe77bc217f1f4ffffa56ed2251e9400024242dd1c6f7000062198f250ec2ffffcd1ea852f10ffffa53483dc6aa6000000000000000000060f6c1914c4200028fb70177c1d000083a499a1bab2ffffa4d8999228dffffb20ce1efc8670002eda8ec2eaedbfff7cadbdadfe110003d0b629974f5ffff6836e9ad7aeb00000ac67a3700c400107875624b57effff37afb6bc37ec0003021753cd7310000e937007a6e77fffff76a14cf4aeffff1f3b63c364ebfffd93201b5e77fffffd4bccabb06a000090f9f8505f9100002e2143de49d0000316875a2dc850003272e7452c39bfffc17285a4cb25fffff7619ba00b17fffc8b1ffd2c287ffff937406c37e20000f0027b54ac9100035eb5b3468398000bb4a3209d4e1fffee394788a94a000033913747956100008cfe21465d34000031e7934a320fffd13a7ecf8814c0007ea9acffc40e000232b71ed1d3b7fff75091f6f0c1dffff743448eb688fffee4bf51abc79bffff580a4f7e42f00009d32dc0dfc89ffff9dffbf81b297fffffffffffffffffff32b8f7336fd7fff56ecaf5f80d200000000000000000005c125bdba43200025cba7cf74a5800000000000000000015b5c21966533fffec97546f5271000350486bad001ffffe00b28f3fc1bfffed6e7ef6d64c7ffef430b5d48253fffd5a8ddadd6487fff3fae230b3305fffec9c1f4c204c7fff96346b34a35c000000000000000000132c3595f358500003f220a4fb32400000000000000000000000000000000006aedea68aaa800000b66168f86b8001f272f5c096480004115f2d193827fff5e9b94e6fbbbfffff60e2abe37e7ffff71805c122480000000000000000000000000000000000000000000000000000000000000000032679d51e314c000000000000000000000000000000000002967a7b417800005eedb58f78a0000422c5cc572cc0003e7c2d48677bfffffa3c8e0251ba00000000000000000001023837c2b48000371a0371727effff5838a336010c0000f6aab4344d9bfff94a92f736b98ffffc5632a0cb74ffffb26ea5d188ca0000001fe64604ec00000000000000000007535add87f1bfffffffffffffffffffffffffffffffffffbc76a25e2d3ffffd74247713be7ffffffffffffffffffffffffffffffffffece3bc9023ffffffffffffffffffffffcda29d8679effff16b41237af6bffff4543c094b4bfffcf9696472c397fffaffafd31bc9affff823db3c04e3bffff902ea9c44ebffffd2440524e91ffffc6d0a5fc3291ffffd2440524e91ffffd487a4a67285fffe31724a19aa43fffc4034b30aa69ffff76c76072b41ffff96ebc0ce547fffff657aba2bb45ffffd2ac828a71ec000000000000000000018a389b91242000065c8ebddf93ffff6a6b51d06031fffa7e07dd31ebb7fff568d5a1a96a5ffff315c5892cd3ffff6556d4c88c71fffffffffffffffffffdf9581185d8fffffe889d0e1cb23fff50ef9601bf9800009733f4ee051ffff7fe68599ea75fffe9858e2435927ffed8f565ab5054ffff4717c00c5937fff540b533d4f45ffffcfdd9496389ffffb474832be9dfffff662f74ab2d67ffff21dfaebbb1000004de40710f8900000126245e71b600002bbbc1c4a01000004a8a462598000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,53557691602574588)

def group3 : List (Bundle atNinety) := [
  (⟨24, by decide +kernel⟩, [
  (110704972383,.density (fun _ h => h)),
  (428803735,.cut (fun u => fastBit 21 u) (fastBit 0x50500000d4c)),
  (12231660170,.cut (fun u => fastBit 15 u) (fastBit 0x10500130001)),
  (9367,.square (sqDigit 0x801002004008010020040080100200400801002004008010020040080107e0030f80100200400801066005b080100200400801002004008010020fb0f8010020cdb080100200400350959863ef350c312b3efa67412825ae))]),
  (⟨25, by decide +kernel⟩, [
  (92923572467,.lower 180 (fun _ h => le_of_eq (Eq.symm h))),
  (76905088,.cut (fun u => fastBit 7 u) (fastBit 0x111030301010700)),
  (44640,.square (sqDigit 0x8010020040080100200411801002004118010020033880100200400801002fbced801002fbced8010032c4a280100200400801002002eb801002002eb801002002d580100200400822bae76b88822bae76b88670b56513d8)),
  (17491,.square (sqDigit 0x80100200400801002005cc801002002348010020040080100200400801002e6e58801001199a880100200400801002004008010020059d801002002638010020040080100200400b996772c4a846898cd435880100200400)),
  (10470,.square (sqDigit 0x8010020040080100200315801002003158010020065880100200400801002003ab801002003ab8010020039c80100200400801002003e2801002003e28010020056a801002004009d707a2ac009d707a2ac00350a5a32400)),
  (5669,.square (sqDigit 0x801002004008010020056d801002002938010020040080100200400801002005cd801002002338010020040080100200400801002001a880100200658801002004008010020040052796119c00ada6a2e6c0080100200400))]),
  (⟨26, by decide +kernel⟩, [
  (143357987147,.density (fun _ h => h)),
  (31693050103,.cut (fun u => fastBit 24 u) (fastBit 0x100033000008fe)),
  (56807105138,.cut (fun u => fastBit 24 u) (fastBit 0x11003300000ccc)),
  (13570,.square (sqDigit 0x8010020040080100200400801002006588010020035b8010020040080100200400801001461f68010025e48c801002004008010020029880100200419801002003f180100200400cb0d6e0cbf15192f21b2f03ed2317844f))]),
  (⟨27, by decide +kernel⟩, [
  (25719037415,.lower 180 (fun _ h => le_of_eq (Eq.symm h))),
  (160877550,.cut (fun u => fastBit 15 u) (fastBit 0x1010100110001)),
  (454393441,.cut (fun u => fastBit 21 u) (fastBit 0x1010100000d4c)),
  (108417449710,.cut (fun u => fastBit 20 u) (fastBit 0x1010100000e8e)),
  (14507,.square (sqDigit 0x80100200400801002004008010020040080100200595801002004008010020043680100200400801002005838010020040080100200400801002004368010020058380100200400350b3566c21350b3566c2145f0420854c)),
  (3207,.square (sqDigit 0x8010020040080100200400801002004008010020040080100200400801002001d380100200400801002001c380100200400801002004008010020062d8010020063d80100200400cb0ca9954af35135a6b35180100200400))]),
  (⟨28, by decide +kernel⟩, [
  (67624754855,.lower 180 (fun _ h => le_of_eq (Eq.symm h))),
  (7980,.square (sqDigit 0x80100200400801002004008010020040080100200400801002004008006a200281800c9a0047b80076200376801002004008010020040080100327560801002b04938010020040064c7623db76956f72e5d117b8b8688bf4)),
  (4559,.square (sqDigit 0x801002004008010020040080100200400801002004008010020040080100200400800a9e003988016be0028980100200400801002004008010020039580100235c0080100200400ab294634577801962003273510026cc00))]),
  (⟨29, by decide +kernel⟩, [
  (23355180108,.density (fun _ h => h)),
  (3792271,.square (sqDigit 0x80100200400801002004008010020040080100200400801002004008010020047f8010020047f801002004a38010020040080100200381801002003818010020035d801002004008008bee8c008008bee8c008006a32c400)),
  (762815,.square (sqDigit 0x801002004008010020052b801002002d5801002004008010020040080100200604801002001fc801002004008010020040080100200604801002001fc8010020040080100200400a57813026585aa7f0fe1a880100200400)),
  (628383,.square (sqDigit 0x80100200400801002004fe801002004fe801002006588010020040080100200473801002004738010020029d8010020040080100200473801002004738010020029d801002004009fd1ce39a269fd1ce39a26cb0a754ebc1)),
  (357716,.square (sqDigit 0x80100200400801002005d7801002005d7801002001a880100200400801002004cb801002004cb8010020030a80100200400801002004cb801002004cb8010020030a80100200400452cd59ac00452cd59ac00cb13da7b400)),
  (317594,.square (sqDigit 0x80100200400801002001a880100200658801002004008010020040080100200617801002001e9801002004008010020040080100200617801002001e98010020040080100200400cb07a4f4c0035185f0bc0080100200400)),
  (10969,.square (sqDigit 0x80100200400801002002ed801002005138010020040080100200400801002003a18010020045f8010020040080100200400801002003a18010020045f80100200400801002004005dae85d0e58a2717e2f9a880100200400)),
  (15622,.square (sqDigit 0x80100200400801002005a5801002005a5801002006588010020040080100200473801002004738010020050880100200400801002004738010020047380100200508801002004004b6e35c6c004b6e35c6c00350be17c400))]),
  (⟨30, by decide +kernel⟩, [
  (100626436408,.density (fun _ h => h)),
  (191484222,.cut (fun u => fastBit 11 u) (fastBit 0x11001100110071)),
  (99143238918,.cut (fun u => fastBit 24 u) (fastBit 0x100011000008fe)),
  (63462150083,.cut (fun u => fastBit 7 u) (fastBit 0x11001101000700)),
  (106092212338,.cut (fun u => fastBit 7 u) (fastBit 0x11000101010f00)),
  (28290514824,.cut (fun u => fastBit 24 u) (fastBit 0x110011000008ee)),
  (4216422312,.cut (fun u => fastBit 7 u) (fastBit 0x11001101000f00)),
  (4516,.square (sqDigit 0x80100200400801002004008010020028f801002004e3801002004008010020040080100200315801002004b080100200400801002003ae801002003b78010020056a80100200400a06c658cc8d350fbdf7a1d73b3aa755a5)),
  (39155,.square (sqDigit 0x8010020040080100200400801002004cd8010020045b80100200400801002004008010020034f8010020036d801002004008010020034e801002005018010020046780100200400962ca9952c19e73666cadecb10f21e38a)),
  (8440,.square (sqDigit 0x8010020040080100200400801002005008010020065880100200400801002004008010020063f801002005558010020040080100200492801002002f280100200313801002004007e100e01bb471ee25c49ac87ad05a0abd))]),
  (⟨31, by decide +kernel⟩, [
  (100630851343,.density (fun _ h => h)),
  (333763931,.cut (fun u => fastBit 15 u) (fastBit 0x1010100130001)),
  (131188497250,.cut (fun u => fastBit 15 u) (fastBit 0x100010003000f)),
  (11152834155,.cut (fun u => fastBit 11 u) (fastBit 0x10101003000f0)),
  (13643,.square (sqDigit 0x801002004008010020040080100200400801002002aa80100200400801002002aa80100200400801002002c68010020040080100200400801002ea3a380100259ae580100200400ba8e8e59ae5cb13e705bd7c16f5e7fafa))])]
def value3 : ℤ × ℕ := (0x417c2b55b331400019215123e1640000cb9d9cb382d80000000000000000000000000000000000000000000000000000000000000000032dd01fa403e0000e3427b40c5f00005893b1ec46cbfffda761a9e1259ffffdf8450a4efc6000006c09e800e43fffbfd27fd181a50000c2be4c2a6337fffe97048abb52bfffc981609e93537fffe9534b643c9c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002db66c52c5ec00000000000000000000000000000000000cbb3b73573580000000000000000000e7a5b7c840d000010640e7161e000004920a9f6cd4800025933d0c33520000bdc1b8a31578000298e2b5e2b05ffffbf2939c5a7080002b45ec078479ffffbefe3c66782800019215123e163ffff6b6a2acbc767ffff58b55e34b5a0000ad17b01e11e8000000000000000000090e60e2a963fffffffffffffffffffe8e8900b889540000000000000000000000000000000000000000000000000147746e7b99bfffea5f95ecf4a0600014f49f2d65567ffffffffffffffffffe17dd82198757fffde6b005e3de5ffff55ca2b0e0c07ffff0c545ac96ecfffff6f0232885a7fffebb76d1a56ae000003cb51f3030c0012bd353e70426fffd61409c9b2bf00010bbf1c8307dcffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff3c0ebe35c83ffff45254e858b4ffffe7f6fb6ecadfffff7626ce0ba7a0000395898f8b8f800008e76ac7dc6bfffffffffffffffffffe1040b46b3edfffff9fa27c0208bffff34b94ebf5ca0000338ccba678200004c31f30b13e00000dda5dcb91b480000451ab9545380000697d32578480000056ee30aa531fffffffffffffffffff9874a26b9af9ffffffffffffffffffffffffffffffffffffffffffffffffffec5e6ceddb53ffffe1a5c721f6abffffffffffffffffffffffffffffffffff5017957da407ffffffffffffffffffffffffffffffffffe6186fed18ce7fffff696256df7f0000697d325784800003ea70dbbf9640000489184df3ac80002f3d057aa1a8ffffe8283e83a32ffffeb781fce81b5000052c0efc9685000000aa7c0d8efdffffc7d3cea04de8000430792351cf7fffed80f07e7d44bffff24bcc5a109bffffa5879047786ffffe2afb2b06550ffffdf89a169b71ffffcc4788101093ffffc5d858a50af0000301dae8eb83c00000192dafe8a4bfffe11924bf8479ffff1c3288afe7700003b7c83fa028bfffeec6c0eb3d4f7fffcc8b9451c27900016088ae1f1b7000118852ec00d05fffffffffffffffffffe9dc65a8f5440000292869d04947fff3e6864dad4b2fffd727e667256cffff559e2cac7c4300003366a13e7230000316a6c8b2f0a00007485c473dda000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002a71f93c6f77fffffffffffffffffffffffffffffffffffc9afb70d478000000000000000000000000000000000000000000000000000000000000000000737b67104cc00001a84bb58e4be00008ec4bdc80217fffe8ec9ecdd015ffffffffffffffffffff21ac133f25200006ac529a11ad3ffff47c42200c0800000b5e0d7dd2b80000a2e014bcf0a000078341c4d7667fffd7711afd5aadffffb5b56f7de6a7fffb650703cbb1dfffffffffffffffffffd505af342635fffe22673c5c9f1ffff9321f3f7e787fffe434b4a2e0157fffd78c8a019ec8fffe67d1269753780002361fcb98f57ffffdb1c6d19973c001255941fde0140003a3e3e7ef53a7fff35ce02a041a000007c8e557778c8000c3eaef99a0c1fffcddd4f790bd800000133d0fac06effff7f6c518639b400001f0724f91d5ffffb5b3972e18280001424908ecaa4fffd449cfdf04c97fff0c32f693d28500002e4c24f7397bffe7cfa5eacf583fff9b3b8c66a0f780000ca181d0f6f3fffd36386cd66c4c00016b1b3e0788fffffd1e3278fc2600003d8b8f3982d4fffeb2b15eef6e57fffbefd153813fe0000c6f8d444e5a3fffd7254f906259fffe966c6326a94000010c14ea9db6e0000000000000000000289a5773da1afffefbc02004564ffffdfdb4df6e2ccfffe862b2c2a6fd8000073070a7c21bfffaec20c3066490000000000000000000000000000000000005b75e133921000007b44c9df9b40003ed862d86c98000000000000000000000000000000000001034947eec90000197a74fc3fe8000019b7350656380002b581b5999e200001e56cfebb8c400000000000000000000525abb532500005455e1ca72d4000164a1ae995b1800071979229f9880000000000000000000074a61ef948200000000000000000004894b010b1d8000092ed416171f00004dfcf183077800009461aa6daf600001fce1f3d6b51ffff48f9053d679ffffcc560750461dffff124747c01b8800004b19512f55c00008c492fbc22080002aa05f1ac7a000000000000000000000ba00ddc57ab0000da50408ca400000909fdba32119ffff99750294cf8ffff41580798bc49fffeea7efbc6588ffff6cbc6e290ff800018cfba632868400003b4bb3a076d00004e1c386d265bfffed6fb76ac46800003f10b8af239000001662ecdcae1000287809c51e56c00002d187b4271900019d2d20995800000073dd93a9005000050753224cc200003783ce2816defffffa8b02c5ff3fffff3ee4c45a3fe00021f546683dd0c0000411fe81ff2c00003b4e7c697a57fffbb299fe4d5d7ffff9fb05646fb100002b5b8c2bc9f7000024e6f8101527fff8ceb1b32f1f9fffe9511fac6e3c00008e130b37683e000072c5f0b8810000067a771500805fffe1f34afac01affff471a19b45ace00026be1ac09fc48000664ef4fa0435000079f18bf59870000b4bbce1b1dbfffffc735f6af31f8000c0c591b27621ffffa9e9174e4a10000002c947d5cef000004c4fedc43a000107e37e561f1e00017257bada785c000286a1b3fcea8000026fe954060000001e4cfecf8285ffff81f9d6f321f40005a42a1c5d15bfffddb17065dd093fffd8ef759b7edbffff39c678f166d80009eb2cb746feb00022ed1d0e8b518000b5a7e2236bde0002a666c5d83440000600f58e12a98000110544c354e380004efce11f7bc9ffff060a6dfeb563fffecb2808b9103000002cfaa348cbc0008f8b69f27d45fffa0b79d8cbb48ffff2c5984442f210001320f56d315140006616f5d0df7c000041d3a561e5400000a520efe62bdffffc510ec6916b800003a7759c71c4ffffa61d232687affffcc4edb8f7f83fffe536374973e93ffff5d7bf9a6d3a00016ffc1595216800012d258976825ffff816e5c9793400007cbeafeca1a8fffdd88a77341d93fff52611f6358cc000060cfbebcdcb0000ed3fbd0f6cbf0008e5df23d0e7c80001decc05aaa6e00029edd03713ab800051cbc1df2476000583542f0d90300009fd4a3a475b0fffff4e090500d27fffbdea27da2181fffeefad27d4bb0ffffcc3f27c436d400000000000000000001e61050a5b29ffffffffffffffffffffffffffffffffffffffffffffffffffbbb4dcb7413300001cfcde815337fffffffffffffffffff35680c163b080000000000000000001739b2b839bb7fffb63ad72ed38c000067938024b8280000000000000000000c2e9d219f3f8000b61a54f0bd65fffe61411ebe1a280006968bb27a9ce000029df88d7c67c00102205b84219a00005b320b31b377fffe625f76b44640000a52ac9b4a4dffff35469eaff5280000000000000000000000000000000000000e2b9441257ffffb96bc784e27fffccc24792c9d680005e4ca4833f440001156472a168a0000689e5cf68f1e000000000000000000032b7a070cf95ffffffffffffffffffff6bd41a940d8ffff1446dafc95b40003f3c07003edaffffebd63d9f9487fffb47c728a0faefffe6a1cf921bbe800055152f6289d20001164b957b5da7fff641f51c16e3400005ed0c3c6af47fffdb9b5582dd58000051714bdd64ffffff358144787f7ffffe4817c6128ffffff5d73ceb219e000098b52bc3ffa000023300605b31ffffff18eecd0d0f40002a5e3bd693fe0000398e24e9397800000000000000000000000000000000000000000000000000000000000000000000000000000,61222354245410300)

def group4 : List (Bundle atNinety) := [
  (⟨32, by decide +kernel⟩, [
  (98321880110,.density (fun _ h => h)),
  (4102,.square (sqDigit 0x801002004008010020040080100200400801000d651280100200400801000d651280100200400801000f8d638010020040080100200400801000d6512801000f8d6380100200400359448f8d63359448f8d633e358cd45c7))]),
  (⟨33, by decide +kernel⟩, [
  (20031837211,.density (fun _ h => h)),
  (47327604450,.cut (fun u => fastBit 7 u) (fastBit 0x101010101010101)),
  (16172766421,.cut (fun u => fastBit 13 u) (fastBit 0x10100010001004c)),
  (955022,.square (sqDigit 0x8010020040080100200658801002004008010020038380100200400801002003838010020040080100200435801002004008010020038380100200400801002004358010020040080100200435cb0e0dc1c357070d61aaae)),
  (1845,.square (sqDigit 0x80100200400801002005fa80100200400801002001a880100200400801002001a8801002004008010020025880100200400801002001a88010020040080100200258801002004008010020025840d9632c5a8cb16a2d4400))]),
  (⟨34, by decide +kernel⟩, [
  (162149392525,.lower 180 (fun _ h => le_of_eq (Eq.symm h))),
  (66659775,.cut (fun u => fastBit 7 u) (fastBit 0x101010501010101)),
  (282320424,.cut (fun u => fastBit 20 u) (fastBit 0x10001050000038e)),
  (10858,.square (sqDigit 0x80100200400801002001a880100200400801002003fa8010020040080100200564801002004008011ea0044680100200400801002003fa8010020040080100200304801002004008010023d446350fe9fd304ac911a23542)),
  (9422,.square (sqDigit 0x80100200400801002003ea801002004008010020052f80100200400801002001a880100200400801386004df801002004008010020052f80100200400801002002008010020040080100270cdf7d54be97a0035137e6fc64))]),
  (⟨35, by decide +kernel⟩, [
  (31723966404,.lower 180 (fun _ h => le_of_eq (Eq.symm h))),
  (33046438547,.cut (fun u => fastBit 7 u) (fastBit 0x101010101010101)),
  (132480152593,.cut (fun u => fastBit 14 u) (fastBit 0x10100030001002b)),
  (6453,.square (sqDigit 0x8010020040080100200658801002004008010020058a801002004008010020058a80100200400801002005d080100200400801002002eb80100200400801002004ef80100200400801002004ef3514553b3114ecc4518400)),
  (24452,.square (sqDigit 0x80100200400801002001a880100200400801002004e480100200400801002004e480100200400801002004ac80100200400801002002e5801002004008010020042e801002004008010020042ecb146d8e3d2638f49aa400))]),
  (⟨36, by decide +kernel⟩, [
  (37476128283,.density (fun _ h => h)),
  (45410209905,.cut (fun u => fastBit 9 u) (fastBit 0x1010011000500d4)),
  (20544,.square (sqDigit 0x80100200400801002001a880100200400801002002b880100200400801002002b8801002004008010020033980100200400801002002b880100200400801002003398010020040080100200339cb1522a44c7a9131e63c00)),
  (2554,.square (sqDigit 0x801002004008010020040080100200400801002002d480100200400801002004418010020022a8010020031280100200400801002004eb80100200400800dfa003be801002004008010032c530800b5220b129d6efa98400)),
  (2665,.square (sqDigit 0x801002004008010020022780100200400801002003208010020040080100200320801002003a680100200509801002004008010020032080100200400800e9a0050980100200400801001d350944ec819050964142684e58))]),
  (⟨37, by decide +kernel⟩, [
  (2834287475,.density (fun _ h => h)),
  (9047320589,.cut (fun u => fastBit 3 u) (fastBit 0x111055103310110)),
  (230865,.square (sqDigit 0x8010020040080100200658801002001a880100200400801002004008006a200400801962004008010020040080100200400801000d44008010032c4008010020040080100200400cb1002004003510020040080100200400)),
  (4547,.square (sqDigit 0x80100200400801002001ae801002002bf801002001a880100200400800f3200258801376003be8011ba003a380100200400801001919ea8010021a350801001c937a80100200400a832c2213bcca585ad4444cb121a2ec00)),
  (1024,.square (sqDigit 0x8010020040080100200658801002006588010020032c801002004008019620032c8019620032c800cb2001fb801002004008010032c32c8010032c32c801001961fb80100200400cb0cb1961fbcb0cb1961fb6587ecfd9b9)),
  (572,.square (sqDigit 0x801002004008010020048380100200483801002001c08010020040080120e001c080120e001c08007020065880100200400801002419c0801002419c0801000e065880100200400906700e0658906700e06583819632c590))])]
def value4 : ℤ × ℕ := (-0x6a31bce9498fffffffffffffffffffde8461302991fffff27885f099c7fffff20cc4c6e48000000000000000000016eafdc8fbff7ffff4651544bfec0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ec9441b6e90000000000000000000000000000000000000000000000000000000000000000000000000000000000350d391fd36ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff582689ed0d9400000000000000000000000000000000006d9ac026d79afffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc8bf1314809c0005ba847fdd0d6ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffd5f1c909ba23fffcd70fba66c4effff89df52ac4089ffff13be778dbb77fff78db32abc9c7ffffc3222d632a87fffabe392137447fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe277cef1b76efffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff919949063a00000000000000000000000000000000000000000000000000008809ad0aa780002efc357372ccfffffffffffffffffffffffffffffffffff5810aaa1e3a4000000000000000000000000000000000012e1f37d6d79fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffcd70fba66c4efffffffffffffffffffffffffffffffffff89df3bc6ddbbffffffffffffffffffff159eaf25f19fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffebafab05d68effffe06ec5e847fcfffffffffffffffffffcd88f0f7656fffffffffffffffffffffffffffffffffffff50561360b47ffffe3ed1fda3bffffffffffffffffffffeaefb2f97b48fffffffffffffffffffe6c375520f7effff8a0acb878da9ffffb55402938c7fffffffffffffffffffffffffffffffffffffffffffffffffffdc05a036add000004afd731f3b800003a855ee5c8c00001a7bad1be8dc00013eef7471b4700001c443fa02ab000000dc850ff031000006e4287f81880000187230506f3fffffe0c74b550c600003a808bd9e32000026616421e8a0000121e2ab1d12f00002aef38e91d8c0000abbce3a476300000000000000000000000000000000000000000000000000091439dd4abbfffff48e6b6516200000d434e47f4dc000000000000000000012e1f37d6d7a000000497ddebe5ffffffd68ac9bae2000000000000000000001253b942c8f00000a8847c07c4c000157ea85e572dffffebfc5fbf27540000ce04169f3d1000080da482aa3100001211ab409577000025ac90a8dd3800015825c34a5deffff835e2055626800012e1f37d6d79ffffdbafde44422dffff8af6c0be3fcffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff370a49872a40008aac76ded8cb0000dde718491d52000333cda200f1f7fff571980b236100008f2bdc4a97430000ad04aaf723c3fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe591767f37e7ffffeb8c1ba8b9f5800077c99478619000037770a28e216800190d370f03e540006672daa0b0b4000022290aeff3e4000100f8245050d800027ed876d461800028c166f7ae890000f180f3137ee00002229aefe0b1880003f9ac19e4fac000055a28d482d1000078afae01b50200015731edfcd5f00005a4fa604cfdc0000b49c250fd4e00000bd6584c7a7a0000d434e47f4dc0000809717039e5800012e1f37d6d7a0000ad7bb5e8d0a0000061e5f515a5480006e359fe7ee36000104cea71db438000a952bca8e49c0002036920aa8c400009749229a2d8800015b6c6f8febf000025ac90a8dd37ffffffffffffffffffffffffffffffffffff9e9f7faa1ffffff28bcb9f81b7ffffc4c402962467fffdac0655ce075fffff0f56bb0dadffffe52130557c1fffff1ec5498d026ffffbd86176ddc8c0003c839620cbf0800000000000000000000000000000000000000000000000002025c5c0e7960000970d45a1a727ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdc64340f6a97fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe3e262ab8e6dffff89af6e578fcffffffa24bd5a93000000638d460e87ffffffffffffffffffffb9219dc51feffff8742f339e0280002025c5c0e79600009749229a2d880000399d098015b00000000000000000000000000000000000000000000000000332d72a7dbc98000249a4b6b360dfffccf8e6d5b8d0000034cc087994fbfffe05684873a8200000000000000000002eecc3c65d10ffffe18cc4c656180000000000000000000000000000000000000000000000000000000000000000015a99dfbef580000165d661bca85fffbb16bb90f115fffffffffffffffffffc67a547bce41fffffffffffffffffffff5c67c8e0fc00002d67dc220a76000028cd8bb582e000031486e1349c8000099ee393154cffffcb345dfd8e79ffffc6d2c9e55697fffd136b86c4b9e00020284aa4e9dc00006a2a0909e3f7ffff5ea477387abffffea5767c66405ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbcb5b896405e00002c0b98bb5a8ffff8ce2d17ee917fffd88d76ea058fffffffffffffffffffffffffffffffffffffffffffffffffffed600bbfb1b1ffff6ec4aef86e47fff9f433d1ad880ffff582689ed0d93ffff577d97cbda47fffbd08c2605323fffd6042aa878e8ffff9b11e1eecadffffffffffffffffffffffd7f3377204000005d42dfcc5fffffff925c42df140000013de6e0fe080000000000000000000050aa6a393e0000000cb060cb7dffffffd2394f297ffffda5f3b79a5cc000008ce079680c0000037f84d89c37fffd960a11e4d7dfffee92d570e5ad9fffaf1fab80a6f2fffea34b94e2a605fffff252de41f63fffea5c750a51f49ffff1b992c85d28ffff03cbfa024a98000192253dfa5b27fff8fd6b8d27227fffffffffffffffffff9fcb0a50d1e00000000000000000000002749c56b6fffffffffffffffffffff406bb08d3e80000000000000000000287f02e60daffff59c6f5f362e3fffe3d373e9e6a7ffffb48ada34a34efffe83eb9f7eeb2fffffaf2ce973bd6ffff65f2ae54edbbfffecadcc667b7e7fffed056a419131ffffca05f571716ffffbd664acc0d57fffa872092c2dadffffe8c72634b94800005630380fd510000704b16688f45fffd312c9bf468f0000361fcd7a14f3ffff8eba59d6a1dffff816f4d7e9eaffffb588d8bf74a77fffffffffffffffffffcbebcc9406dffffffffffffffffffffc21c8f5ed977fffce7ba9662b89ffffabefb5144967ffff9e006881af7ffffffec971fd827ffff64d842b2e7ffffffec48352125fffffe05d2f614a400000000000000000000000000000000000000000000000000000000000000,32470526118563522)

def pc32 : ℕ := 0x480000015000000000000000002846000119300000000000000015804400c001100000000000000b5526c272b900f000000000000000000000000000d0000000000000000000000000e8b00000000000000000000000a800900000000000000000000068a0d07000000000000000000000000000000000000000000000000000000040000000000000000000000000002000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000d19f2e2bd628c97acd2960000000019b261bb5c04778c9214000000000031e0b8027c576c51120000000000005fb75674374bd09000000000000000b34e64170b4f8e00000000000000014a5c06eb0f0c00000000000000000253f6cace0a00000000000000000003e6aa4d88000000000000000000000009cc860000000000000000000000098c050000000000000000000000000b830000000000000000000000000000
def pz32 : ScaleData := [(27538,0x81b81396d81380a96d64284f84f9c7b2092b92b85164381b92b85d59d8875a681396d92b59d85d8875a681380a96d8516438875a68875a69d35e464284f84f9c78b38ed8ed78554b8b38ed8ed78554b92297a8ff5b78eb5de92297a8ff5b78eb5de86f91d9228ff5b797a8eb5de9228ff5b797a8eb5de86f7fb91d8595a69585f59585f5a086be8595a69585f59585f5a086be8cf841691841691730800), (12998,0x4e072599d72596099d8678bb8bb97950c6d76d782d7454e06d764b6f27987ac72599d6d76f264b7987ac72596099d82d7457987ac7987ac8116798678bb8bb9797917c37c39655fd7917c37c39655fd7ac74489d89686b8797ac74489d89686b8797607287ac89d89674486b8797ac89d89674486b8797606c7728a6aa6c8118618118617226b0a6aa6c8118618118617226b0a1f8e56ba8e56ba5a3800), (10075,0x7498b79358b79549357b88198197048c185f85f81c8a674985f7606a07a18748b793585f6a07607a18748b795493581c8a67a18747a18747a486c7b881981970496578e78e77086b96578e78e77086b6da8c77667788818f06da8c77667788818f06d09c96da7667788c78818f06da7667788c78818f06d04e09c979d7ec7687b67687b67df87679d7ec7687b67687b67df8767fd8397d98397d99e0800), (8577,0xb206fe7ce6fe8ce7ce7bba17a179e580062d62d89e7cd4e09d380080072e7a19028329d380080072e7a19027328327628338d285f8d285f8008008455e95e961b91665b65b7548886ea9a59a58ac77877564a6a480c64986488b9b695c7f49b779c8008007756a480c64a64986488b95c7f49b69b779c8008008006697e275f7fe75f7fe61f74699781e8a18028a18029e18ba800800800800800800800), (7340,0x5b56be74d6be76674d97c83b83b4e08005215215bb9a4a4badf8008008d36d69428b3adf8008008d36d694289a8b3a4565c72d92a72d92a8008006847c57c5b205708318318f8a9ca907cf7cf7085647ae8137e6a168238d08527ed81a5ea7dd7308008007ae7e6a168138238d085281a5ea7ed7dd73080080080083e5df715a59715a595dc98d7c2a218eb5a78eb5a7a24673800800800800800800800), (5247,0x7687b56137b55406137db9249246b54fa560560771b20768560a6e7437c78087b5613560743a6e7c78087b5540613771b207c78087c78088268b77db9249246b59ff8ac8ac99c7179ff8ac8ac99c71791b9f570167f88a78b91b9f570167f88a78b61297491b70167f9f588a78b91b70167f9f588a78b61267d9749d57f88d78708d787074f7249d57f88d78708d787074f72484b6f783b6f783b76f800), (3830,0x4e09237f3923a447f39567b87b88eb80090690682e85eb206fa8008008139786dd80d6fa8008008139786dd5bc80d7d27a27ed6887ed6888008006aa8488487157b39a89a863a70784d6586589c68f970b6647217b26c58fe8f599c8df84e93b70280080070b7217b26646c58fe8f58df84e99c93b70280080080085e89764a83764a83755d86e7a27699b67c99b67c9aa3792800800800800800800800), (2542,0x80068584197b8007bf80086c794800800900700800800800700800b208665bb97b7bf9004e080079aa4568580084180080079aa458665bb80080080079486c8008007798878008008008877798008005b98706329e56eb872a477909ce61b91578e800800a479ce61b79091578e5b96329e58706eb87280080080080080077e97a88268680080080080088268677e97a800800800800800800800800800), (2395,0x800690aa99708005578008f07108008005cea328008008005ce7a88008ac8c9690aa9a328008587547379708005578008008ac8c97547378008008008f071080080090f6f180080080090f6f18008006387e28d57798476f96387e28d57798476f9b209859c872b88781e7b99079c872b88781e7b99074e080067b8008008027567fe8aa8008008008008027567fe8aa8008008009327a56ce85b800800), (2360,0x80077d75f8838008a1800527ad980080060c9f480080080060c83880054a61177d75f9f48007c8ab69ef8838008a180080054a611ab69ef800800800527ad9800800970690800800800970690800800658b2060b6bd7626b6658b2060b6bd7626b6686a769a89f59434e089e94a9a89f59434e089e94a97a80058a800800a439095bd6f7800800800800a439095bd6f78008008007fea97802569800800), (2338,0xb208ee5358eea4f53585e7397395ef8008188188ae77d4e07e880080083e9ea712acb7e880080083e9ea7125b1acb7528837c26167c26168008007a28c78c7a11743848848a958bc8bd7b87b856b7446ad70aa3a8d778f8d29538f65c672987172e8008006ada3a8d770a78f8d29535c67298f687172e8008008006f288f88d79c88d79c83586c90e7717738647738647cb794800800800800800800800), (2005,0x9588b27e28b29c77e28d682f82f69386982982980f8bf9588296ef87e76871d8b27e282987e6ef76871d8b29c77e280f8bf76871d76871d8366958d682f82f69373e9b09b0b2075c73e9b09b0b2075c76d6f97cc72b8b381876d6f97cc72b8b381861a85c76d7cc72b6f98b381876d7cc72b6f98b381861a9d585c7447907f88617f88618198247447907f88617f886181982470088d8be88d8be733800), (55,0x8008928e876e8007188006e09208008009b96478008008009b9a4f8007736e38928e86478005b188d91d76e8007188008007736e388d91d8008008006e0920800800b204e0800800800b204e080080096c8d88809326b976e96c8d88809326b976eaf778f6947806ce7289478926947806ce72894789250980087180080071374b8ed8b580080080080071374b8ed8b58008008006cd7219338df800800), (18,0x8627217b072170a7b073b79e79e8af8006e36e385b73579e91d8008007f78748df85091d8008007f78748df8f68507a58cb80978c80978c8008008c58628627518e7b20b207eb9f27194e04e081560e75e79e72a6e77db7888a28628d691982587880080075e72a6e779e7db7888a28d69198628258788008008007c28ae9509039509038ae7bb83e7526b06fd6b06fd752845800800800800800800800), (16,0x8408c36f48c386d6f49138428426cb80099799798a7aa7c066980080077b54173d90c66980080077b54173d79390c676856885abf885abf8008006ed7be7be9354e083183166ab10b207cf7cf9964f082f68972478a9107507d19778dc8766f08b080080082f72478a6899107507d18dc8769776f08b080080080068896b7437aa7437aa9326b29786958bd8568bd8566ce94e800800800800800800800), (24,0x8cd8478c68477468c66b28258256c7b2071c71c74380e8cd71c9aa89796b7e58478c671c8979aa96b7e58477468c674380e96b7e596b7e58c3a456b28258256c78566ca6ca89e89f8566ca6ca89e89f7e36f38d272f8d57977e36f38d272f8d579762a66b7e38d272f6f38d57977e38d272f6f38d579762a8e366b7a490778b85078b8506ce7fc7a490778b85078b8506ce7fc9c59d15b49d15b4893800), (31,0x85272b88972b98c8896a38928926d24e09159155e58e4852915811acc82866d72b889915acc81182866d72b98c8895e58e482866d82866d916a516a38928926d274b7647648178a574b7647648178a588880676c78485a84388880676c78485a84389e73d88876c78480685a84388876c78480685a84389e63073d8ca84f7e46987e469888a7838ca84f7e46987e469888a7838977a19327a1932825800), (10,0x80b64a74a64aa9374a9bd89a89a8ed8007cb7cb9059f67f58358008007338bc9b68b68358008007338bc9b656d8b66fb60a8cd7448cd74480080064376676671367389189180285d98d76f76f7fe7a38948507448308e578976c7b08bc7d071b8778008008947448308508e578976c8bc7d07b071b877800800800b205f79605f29605f27a46f74e0a096a0a0e6a0a0e85c909800800800800800800800)]
def pg32 : Array ℕ := makeGram 105 pz32
def pp32 : Array ℕ := #[
  0x0,
  0xb435210,
  0x6524301,
  0xb514302,
  0x0,
  0x0,
  0x6504321,
  0x9523410,
  0x2423510,
  0xa523401,
  0x9513402,
  0x0,
  0x0,
  0x7523410,
  0xa503421,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x6214305,
  0x25453210,
  0x19453201,
  0xd352401,
  0x6241503,
  0xd321504,
  0x1c452310,
  0x19435102,
  0x1c420513,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x13352410,
  0x12352410,
  0x1a542301,
  0x0,
  0x1e542310,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x3432510,
  0xa421503,
  0x0,
  0x11532410,
  0xc354210,
  0x9235410,
  0xe532401,
  0xd523401,
  0x0,
  0x0,
  0x14532410,
  0x13523410,
  0xe321504,
  0x1c351420,
  0x18531402,
  0x0,
  0x0,
  0x20453201,
  0x18453210,
  0x1f542301,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x17542310,
  0x0,
  0x0,
  0x0,
  0x0,
  0x1b453210,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0]
def pd32 : List RootAct := [(0x2310,0x59a74a64b950603f7d7ac51932345daf423c6cf9ae569f16265c98eddaab5274d870b161c17dc376cd5a3d78edd395ab15aa52a19b262c17ae4e98f9e3a70d9a4a911a24280c982e3868c16284880e58a9426488901e182840608080), (0x3201,0x68cb8f3e4cd8b061bf7ae5db76acd19f4274d992ac56af56a53974a4c88b123c6870a0bf80f9ebb78e9cb86cddab44a892234280f9c3c74d9a325d9b160c97ae5aad52c52a13984c58a9222509901e3868a12305880e181820a10080), (0x2301,0x59992a9cba505fc07d7a8d8932345c9f5a2c4cb8eed0af1e367c99adda9d36ad4870b160c37dc366ed5a3d76f1d393e70f1d36692a2488d0a0325d6ab54b14a866c58325eb93984c3868a12305880e58a9222509901e181820a10080)]
def pool32_0 : List Key := [(0,0,true), (0,1,true), (0,1,false), (0,3,false), (0,4,true)]
def amount32_0 : ℤ × ℕ := (0xc0e66673d19ffffffd6895bcd68000066e12e0ee47fffffffffffffffffffffffffffffffffffffffffffffffffffcee27a106da0000606357af47e0000014058588d59ffffe18b8e7733a7ffffe974618f56bfffffc21eaabdd1fffffc26f4fe483e0000215890f7051800001e89f2fbc4c000002bbc9f16c90000000000000000000002b9b0847ddfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc937856ce3fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe3b33b206687ffffb7511f1930c00000000000000000000000000000000000000000000000000000000000000000000000000000000009e704376c7400001ed90edac527ffffda6bfc4b1cbffffea6f6ddb76c0000000000000000000000000000000000005ff5805c80400001601ef9d54bfffffc40bb692f0200001054a6149c08000001e2d7d7ee600000cc7e8dbefffffff9cb1240bc57fffff1d7e7cbe2f000004a5d2c14623fffffffffffffffffffff540b134f33ffffffffffffffffffffffffffffffffffff435708e6647ffffca2fb70ac8dffffff69a79f4b67ffffab23f65f43ffffff3ff8b633470000079e9fbd1e37ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe2a8721ce3fffffc0f93be691fffffc8df5ea391bffffff49a9c785e7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffd883962a859fffff3fb2f910cb7fffffffffffffffffffeecefd5ad497ffff4c32f15b7e3fffffa60f9e89110000000000000000000000000000000000009708b536f9400000282ab22cb77ffffd455a033617ffffe2e31343e427ffffe5905bbfc260000000000000000000000000000000000000000000000000000000000000000000effd00a7d1fffffc4de0c853ec000017043e0c36c7ffffc65ba84c8fa000009bbc069c55fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffadd9bbcf734000000000000000000005999e594047fffffffffffffffffffffffffffffffffffeff49f5b9657ffff8d64aa8aa7ffffff119faaa6fd800000c7c0bd0cf8000000000000000000001fbcc7b6c23ffffac91487b3bf7ffff976ab4d69fbffffffffffffffffffffb2f6c1e262800000faa0d3781c80000650c4318bf400000b2edbc14360000075e9a75c9c7ffffec29b12767cfffff9dc7f0c45d4000015d137d308cfffffaf53df2428800000958340354dffffff11d3d6201bffffd8d4f608bf7800002ebc445a58e00000457abbc6f10000003a95205718000029fd4958f2f800007f8172e237dfffffffffffffffffffffffffffffffffffffffffffffffffff1908b5f423fffffb40d5c5a1c40000003b93ba72690000000000000000000000000000000000000000000000000000000000000000000000000000000000017e19d0002ffffe0b12ea0a05fffff91e6213f60e0000032e71ecd348000019f0524a62f0000003ad9f4e7c20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000055b88346e5c00001a2fcf63e90800000000000000000003df7d1a575c00000000000000000000000000000000000000000000000000000000000000000000000000000000000704567827bfffffd23ff9e1aa800003000e997124000000000000000000000000000000000000c12215fa7000000000000000000000000000000000000021c724969630000024227d7ec43ffffec79bd3e50bfffffdc18059225e00000bb9978d933fffffd153b528864000007581b7707d000001b69832eeabffffbfe0cf6a968fffffe8ab64403880000214606b5a1e7ffff9f70168db7a000013df8f766b2fffff88a50683978000000000000000000000000000000000000877775374e00000b0314aa923e000000000000000000003b118801abffffff9de3debc72ffffff1072be7ccc00000000000000000000708ea6ae03000003da3010935280000324be4ced81ffffc599c412691000002defbc99725fffffe91a3233807ffffb4a06d4da82000047bfd02fb7bfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff5341a35d25fffffdc9231864a80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002987557e86bfffffae341dacb7a0000102f6f00025000000000000000000000000000000000000705fc21067c0000093b6c10fe8000003f582f609a8000000000000000000000000000000000000000000000000000491fd9ce8f20000285521a57c8fffffeb83aae071800000645e447df9fffffae0a3408116000024b61b27f1e00000e54c103c5440000000000000000000069c65ca386bffffd8603cf01f2000000f8ef05ae81fffffffffffffffffffff0e814caa7a00000000000000000000000000000000000000000000000000020a1c988a96000006f23c46ca2000000000000000000001378afce7680000000000000000000018f50bd033b800000547fb688680000000000000000000000000000000000012ad53ad107fffffc169620baf7fffff8940d2edf2000000000000000000000000000000000000000000000000000117c9a523dc80000e95b088b08c0000056599f3085ffffffa3c0710e0fffffe65ae42f5c27ffff924433ab06fffffffffffffffffffffe2e427de96c00002b26ac495ecfffff8fcfd1f601bfffff3cf6c7ace10000000000000000000000000000000000001a68729aa8c00006781adcdaf50000005e9db5501c00001201eb5dc578000016576f7a099fffff699616c502fffffedf28433dfdffffee4df313203ffffffeae9bfabbbffffef373d17211fffffffffffffffffffff16c4e9024afffff6c52404f027fffff79898d5a0cfffff698ddde8f77ffffe514b196fab000000792ca5875ffffff71a4800c5b7ffff9e9d48a37effffffd836ce5658000000000000000000000136d2f346f7ffffbaa625313b7ffffae8806e0cc6fffff71c6aecee13fffff467fcd8342000002f6c443c4b20000000000000000000000000000000000000c80814d95000002e69a120a6c000000000000000000000138c11978800000aadfd282a5fffffe062ee75b45fffffc0aa1f11060000000000000000000011732c2e327c000017833fd24ee000003436ff9b143ffffcb9d5dc01f3ffffeb6c7061d658000010166ce8f65fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff25a1df21e98000048d65d69c8c000002e12b9b4a3fffffffffffffffffffff22a42e6779fffff6d6ff721e480000287b96ef3d7fffffee675740408000003074db09a6800000bb7c0ff6fc00001c268ca1456000000330deb2693fffffc9f4269fee7ffff9c46d477d8ffffff78dfd51f8dfffffe1f95a628f5fffff960bde9ceabffffb23360ec9fefffffcc5bb2d4b44000005331a06da3ffffffffffffffffffffef297cb1a9fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffa8bd177a8ffffffee2200e19a9fffff5dd1ca22a5fffffba3f07acc13ffffbcaa30025b7fffff543ae4b823400000567dab45abffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdde8c2d0abfffff9962f66147fffffc81c9e67f0000002a01eb7d3fa7fffc825ad4a5560000006a826e72750000018b082699ac00000000000000000000000000000000000000000000000000000000000000,16158680262410996)

def pool32_1 : List Key := [(0,4,false), (0,5,true), (0,5,false), (0,7,true), (0,7,false), (1,1,false)]
def amount32_1 : ℤ × ℕ := (0x15d55c834f780000c15eaad08efffffe5ac920ca6effffe4ec6e247123ffffd824f7180bcfffffa4d599f9fc1ffff3fa4c9877f87ffff813af93bcc80000182a9fc47070000014c2c8c4660000015d3116a6e900000ca22b72f82bffff670543a9fce00001fcc45cf87a2000004efede7e5c0000167d5aa3b49200000bcba8e6c3afffff43bf006f2500000216541f29e57fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff8683e01e49bffffc96dd72fda17ffff81ecea3d1a1fffff773cf1bec9fffff0f46c4d9225fffffffffffffffffffe2509fd68075ffffe9c92696bcb000012bee92b575a00000754b90dcdc000000a17469d3e800000000000000000000bdfbaf8165c00004f56884a00a7ffff2ffc37c8b19ffff9d80c541934ffff9e0d6a659239ffff9ff80840c2800003067a4d299fe0000c9d160184cd7ffffc7134f23017ffff21aaab40cb2ffffe4ad8677e8a9ffffedc090a31b07ffffcb033869fffffff5bc9cee38487fffeca4b76df1fe0000c38fcb59e8000000b217ad0436fffffdc7938f9a05ffffe94f018cc17a000006dd747cae70000000000000000000020e02eb384900002d5f1ea7999200000c7940717d400000a0e2afff1540000bbdd6cf685efffff92e6a94580bfffffffffffffffffffe604c4c4c0f000003e07f7f5af780001daca86c6e72000048b2ecd8c15000004225a1791480000875e48ccb5780000943f7baa2f400000f4cb9c857280001682379d732bffffff9ad8a9857fffffffffffffffffffffffffffffffffffffffffffffffffffc581326d7d4ffffe75b30de675bfffff4f1e769e937ffff1225827b7d7ffff8dc804b9c940000224875215934000031306c74fcd000008517beaffcc00002feebe09e95800007ab382344de000005ab9deb2beffffc70d7073a2b20000127e3eebd53000003599476ced40000382e12724eb7ffff830e22aca300000d3d660ba8578000302188d9850a000093001cd98b00000168efc560cf000006352da446a48000097aa1c1c60dffff826c475e1d87ffffffffffffffffffffffffffffffffffffffffffffffffffe159f35aa4e7ffffc03cff6624600000000000000000000154a9104d3e000001e0b253bd1ffffff5e6e3d2e8200000e357d543fe800007b03dcd65e60000170049e441e00001e03b9e709740000027222d0d81fffff09548af364800001af7358aacb0000102fae634a2c00011735d6c44d8000024bcbfce2dde000079ef1bbfe15000032542f8fc527ffffcc948a4befdffffc76196acc4a600004445469729efffffb1b8cdbc86800000be4b069d767ffff9d12982e59fffff8cdd4e504ed00000339e760a3f0000025b163c6d850000055eccaa73c000005f32854a29f7ffffe40d4c90209ffffd68968cbe350000157a4dea6df6000000000000000000000000000000000000000000000000001177a3ad0217fffff65787b60e000000156089ca84bffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffea4faf2847bffffebdff1d97a9000009fc2ba5d48400004b840f149728000033ab0062befffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff92cb6fc50a4000000000000000000004c542443b7c0000369b20859d70000108d50ea6058000036789c0d29afffffb01f2a1d367ffffe0356159105fffffc21ba83f76dffff716b3859474ffffffffffffffffffffffffffffffffffffffffffffffffffff6eaa7314d47ffffffffffffffffffff81518c659280000bd4c5cbd37bfffff10289b6cc17ffffee8e7259967ffffd1b0e28b28e00000eec9ccba9b7ffffe12de7ad5a5fffff9f6a18a9e7c000026c08f72eaa00001014ea998df4000024b9ba585cfffffe71697ed57b5ffffa3ead08cc61ffffecdeae8ea48bffffedd4c0c6bb4fffff347b4357a6bfffff2dd249b63100001377039966c800001865e47e0ad7ffff8207f84902000003e1c0a040968000064356affbfbffffa0c1e398a19ffffe7a50a0590c7ffff78a9aa0d374ffffe56a1bcacba3ffff516a10fa22a0000002b85fcd1a800005fbfed1103b000000b0c34659b6000003954f3a96280000069528beea800003f09849b5fcffffe067df0a72900000d8c4fa9c6a5fffffd2f11fff547fffffd5e564918200000cccbab4372dffff9b7a647791dfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffd1020d9a84800001e0fe72e9e3fffffc7f365ef0fbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffd7712079268fffff9f298e3f7b7ffffeb61edf486380000858c6d562400000500d61f484ffffff4f5be4f92de000013de5e08698fffffd9b43bc2bf8000000000000000000000000000000000000000000000000000d6852c5703800005ade7a95259ffffee5ab4694263ffffbb86ae6cb8d7fffe8010b3b281bffffdf4de000430fffff74e85f4b0bc00001609ca11240fffff8e5281a146800001fad47cfedefffffea8224c9bcc000000000000000000019bdb4018eabffffc4f67826e1ffffff727661d9bc3ffffbd1ba96dd06fffff004c733a24a000008bd01571fd800000000000000000003f1af23c5a87fffffffffffffffffffe3a6e93f68a7ffffd8852a3813600000c3bd4bc8a680000747e6213929fffffe4f02ddd9280001a1e98bcaea600001a4e93b89377ffffd4d28a2eb9000000ab195a35d4fffffff3d87a3f27fffffbc19b235800000034db36fa97e00002511595ec84800002a3952058d1ffffe8e9a101c9300001df5b1e675f0000000000000000000014d762a1660000002e3c798834800000e67779c62e7fffff797d933aefffffff8698a2a483ffffcaf5d5ac69f00000c41ea388e59ffff72dbacbc770fffff9e572c37718000008be5ff186f80000cb8c86010d5ffff0e5bcaf1b46fffff0713db00987ffffe6f0fffde64fffffb4dcacf587c00006d96e3dc558fffff940db26feafffffb972c20408efffffb8c4333e3efffffdd52526db06fffff9cc6e67a0f400001a0917ad358ffffffb57046b136000013c8c3a22488000083fa4fca18c00000f1906bfcb5ffffffffffffffffffffe7db36f86dc000000406f891d2bffffa8428f01741000002086e24ec5c000002f136cfc090000057db2e47a97ffff3f102ee91cdffffed57ac54eabfffffdce39b308bd000000cbce10d917ffff7c6682a2431000015f27b83c790000035bdd089e8d00001a3b353cb1320000f850af1f6c8ffffffffffffffffffffff637ae809b000017d5b8a4fd6a000009ee7107a69ffffff906d81fce800009e2f94b3cab00000a5f20f813a9fffffffffffffffffffffffffffffffffffef4f43b15bcfffff71666de993bffffc0d09f333837ffff879e8fe20d1ffff4f0db6bbdd3ffffffffffffffffffffd3380c50e877fffec06786655b00000526df2ea8ec000003d830dfa4f0000077716a7e5f700000889e5b95d21ffff69599ff1538000000412636386ffffffe32d3fbf95fffff9cefa72833a00004d8019a5375ffffff0a68928d77ffffe69e2a85663800004d26f98c52c00000d94ffd641f3fffffffffffffffffffffec5129888000001cefba0ad3bffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe0733f7b287fffff97ddc3e54d7ffff848660bb315fffffb38501d78d000001cfd1c6a970000041d4e03d221ffffffbcb1c48b8800002583336dde5000002b5a3a8f163ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff8261dfe8923fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc13b6db202bfffffffffffffffffffffd456ceebb60000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002c290a4a63000002a37dade1e400000508d56e3b2ffffffa6d524ddd000002df18d71a4b00000039c82d06f400000000000000000000a179b2590ea00000211506ac0800000000000000000000000000000000,45660319208986812)

def pool32_2 : List Key := [(1,2,false), (1,3,false), (1,4,true), (1,4,false), (1,5,false), (1,6,true), (1,6,false), (1,7,false), (3,4,true)]
def amount32_2 : ℤ × ℕ := (-0x15b4e407cba800000000000000000000157de44d20000000000000000000000000000000000000000000000000000000000000000000052c0f89c4a400000bffd3300f3e00000c8b46ba9b100000000000000000000331ad28f4797ffff4ada0d8d9ae00003fa7efda0b3fffff56451c483d7ffffec5d64fbc1e800002d3b6b252dc000003c2721a230ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffed51d2f26eb0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008b093e9a2600001a5e12111dae0000386a627f14e00000781e880e3b40000000000000000000083a32b16e0c0000000000000000000077d47c708560000021db1cbbff0000000000000000000000000000000000005758af1adc00000000000000000000008696c6dda4000000000000000000000000000000000000000000000000000541a5cf80f5ffff9e8b5ac125500001474729846b7fffffffffffffffffffe22b25b00a8bffffffffffffffffffff9dc0ed17535fffff550b0d48f5800001d4459ccb1dffffffffffffffffffff6a31f9ad197ffffedc7b2447627fffd737131b3140000049b784fe3ff00000000000000000000116161b77450000020b39d9efb800001b53162a2ec00000d70fed6ee2600001055eef9f9e000000562fa865da0000002ee1c88e67ffff85265f0b0d800000118f93b3c3000000000000000000000000000000000000af85d42aaf800000000000000000000534d3f7b7bc000009e89616db700000000000000000000000000000000000037bf5f4813a000000000000000000002afa6ebea9c00004ff6e30ebf980000dd54c20428400001d4a1bf82e5000002980af8195600000ec6aafcdcc8000000000000000000008759a0b81c00000962c328bcf8000032450a49b990000013c7eff4985ffffffffffffffffffff2147f7d0ca9fffffffffffffffffffffffffffffffffffe6443611ffa7ffff07c8f443543fffff64132d3d9200000531446968400000000000000000000043fbb4fcf71ffffbdbd3a99ac90000026d707117bbfffff57ce663124800003b8e67d75e7ffffb8f48c6b4bdffffeaf5dfe25ecc00001ffb49375fc000002fe6217247a00000cedeaebd3cfffff699153bb8b800002f1040c6428fffff6f6cab8a36400002edf72e9b58ffffffa3f0d88013ffffd61eac0cf6dfffffe0c86c04f6c000011b1425391d00000ce1467362b000003dbaef9cad87fffeaafb08033ce000023e9bca927dfffff7ae5c87be5bffffec4cff777620000189e4b4dd26c000067293cd94e0ffffff46484d2a5000000fbc4231a9afffffe7dfb34ffb7ffffd84dfd57b9efffffba948e7b780000004e2a44f81d000006336ba9ddf40000172c6c3020bfffff90ed225cd79ffffe21f5740390ffffff900f6ce73c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000072f2f662dc00000000000000000000000000000000000000000000000000000000000000000000000000000000000613ff91fedfffffffffffffffffffff9cb3008d85000000000000000000000aa9d5a5e6afffff1fd935a2b0a000003058d1eac9fffff95b88f98e89fffffe4e4a4678c7fffd50ecde3c8e3ffffeb16a87fc5e7ffffdbd5142f55c00000681574b6887fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffee613ee34f77fffffc85a9a53d27ffffffffffffffffffff24c5e8f47dffffe60efa50a95bffffd7347486fa80000048800217363ffff7ab33283d3effffeb165bf425480000c4a2a9242fd7ffffa4d338e7900000032da80ec83300000fdff40250f400000ef8a458e1dffffffe51efca1040000000000000000000006b6178f9ebffffb76549198abfffff207f53f73e1ffffdfc90979bf1ffffe7fc6a2aff07ffffef685a9e4effffffbd705392bc000000000000000000001f6f93b057bc000043e2044cdfb00000cd2230f0fd5ffffb899298a72f000005d69d2722be00001d3448cc6fdffffe5e8f2fb6d2bffffde4b3a986dc000000000000000000001456e815eb2000002aa5bd4bec4000044abbe0b897000002c5391d4987ffffef791df66e3ffffd26c1ed580e3fffffffffffffffffffffffffffffffffffffffffffffffffff8a976ac8bb9ffffc78e57017defffffac612ccc53fffffffffffffffffffff74ef7605496000000f595699cdffffeb2f86f7bd93ffffffffffffffffffff0a31c628d5fffffffffffffffffffff99cec071f61fffff05e3d8086880000094f01cbd5e00001f51ce565ba000003e9ac335ca7ffffecb8832a5e6fffffdad1c97ebffffffd7483a07c2100000338bbc787d400004f5f54f93da000003eea3d1380ffffff98d419040c000000134e5156dbfffff776abfe99efffffa2572d92ea3ffffe886e35cce68000040d90025f2e00000356aee8f3f00000451b88ce187fffff193ff9eba8fffffc0eada24f59fffffffffffffffffffffffffffffffffffdc27503360efffff6bf2166df1c000004e745619c0ffffd9dbd20818f40000187851224aefffff735f8beb7dfffffd20564f2a577ffffd0fcc63f423fffffffffffffffffffff34ef11607a000019241ce725800000406d3440f6bffffffb245f65b1000000000000000000000116937a840800000000000000000002588be782cf00000e6d1a98fbd5ffffaf9cac44875000002b5ebff515fffff6cb57799b7bfffffb0a2f6f95bfffffb514dc8d1acffffebe7e4b8b6abffff6a6603674ddfffff220b31ce36bffffe2af419c23a0000000000000000000010a70ca1732ffffffc1f3cab5b4000010136693724ffffe883b15c3bc000009bad84912d7fffff8200ce768c40000a3876b32619fffff14e96e69cfc000043d084a843e0000101b725b03e7fffffcad1ded0bcffffffe898f11ed0000032b3dc22d5fffffe406669b3cb7fffff0f34569f8cffffe4ede5d047d7ffffe67dfc8c074fffff7ff44447a2c00003ab30004c20ffffee7ba4283f0bfffff4ab8b55a41fffffd3173ad2a1800003cc29cf64150000307634b33380000049cafe847280000108d8bffaabc0000964b87bf87400000ee00384b2ddffffffffffffffffffffea21b6b132dffffe630fe19a537ffffaf933155de3ffffff1a7d9911dfffff3cd26f2852fffffdb4c78bf948ffffe210b0099c65ffffd60d7bb2fc70000000000000000000007c30a55f01fffff6902bec2037fffffd37e5a7647ffffff3d3ae7fcc3ffff9752cd9a91b7fffd1f521bb89c8000003b123f708d00000fbc2c1cd9bffffffffffffffffffffffffffffffffffffc6e90a28136ffffef7ab13cece3ffffe91a8bc1a25fffffffffffffffffffff763293565d00000ed6ebd02fe3ffffd72dc61077a0000064be68a9307ffffdc4ec23faca00001442a03eb8380000776923497d8ffffffc7db96ec2bffffef31e0ce5867fffe9f7e756323fffffef37ac1f02bfffffb6fb0fb8531fffffd0e1da4b927ffffe3332b628effffffaffa519713800000045537d8fffffffcf58ba4e160000023f4ce1023ffffffffffffffffffffffffffffffffffffffffffffffffffffddd3619a9c1ffffd3739be3cc3fffffffffffffffffffffffffffffffffffff540d917b780000b3339c21f9afffff10c56797ba8000047b57013c9e0000068b781bb3ee00007e23414d1ee000006fe2695caa0000002240e1e378000002244c47247800001044aac55f7ffffffffffffffffffffffffffffffffffffa6ffd9dca47fffff0fce40d9eeffffefc9ffcf9fcc000020889f46f6cfffffe61abf5acbbffffd3a6f61297d00000000000000000000095106317e6fffffffffffffffffffffb2a1561cec00000262a0abff57fffff6c55449178800000000000000000000e0a86ece8cffffff2cd81f73800000943dbc69ccf000000000000000000001128b68239dfffffb79973df2b800000ddf0e40437fffffbd9418cafe40000000000000000000000000000000000013c81eaec3600000dfd779f53d200001644338a1d6fffffec5c1f41e52000023742cc7b38ffffff8e5f93b1cc000000dcadf3611800000000000000000000000000000000000000000000000000000000000000,57902884120032672)

def pool32_3 : List Key := [(3,4,false), (3,5,false), (3,7,false), (4,4,false), (4,5,false), (4,7,false), (4,8,true), (4,8,false)]
def amount32_3 : ℤ × ℕ := (0x28aa7df4a7b7ffff7e8f8c881d7ffffb11386070cc7ffff798f4640affffffef108f39a5afffffa1e1c8e224bffffccdbf186e3500000218cd6b017ffffff8305ad7a6dfffffcbbe366a51c00001bf72655380fffffbc7943ac22dffffde1806ac0cd7ffffeca38a2ef05fffffc0c4b684747ffffac0f266020bffffffa81a6822c80000c8fe36751b8000001b055c19c1ffffffffffffffffffffffffffffffffffffffffffffffffffff36223c1f83fffffc5e9fe7bd5fffffeb067f47943fffffd92f743a1d4000005d1cd54b14fffff4b2a0069469fffff3c814444390000000000000000000011004b211d900000a546b50c00800000459e2a332a8000027f60d7def9ffffff1824b2c83400000000000000000002bd1814c05b7fffffffffffffffffffda7492898dcffffdfb60c539837ffffd75d968595cbfffdf785bb44d56000015c87da79e7fffff72810d27203ffffa515eee41cbffffe374d12ed60400000ad6ffd9475fffff088f051b0a9ffffdcb8fd633d57ffffe650d44f74bffffd7dfc2adbaf7ffffa5797ea887e00004113e17f29480000e68cf37f602000016634d31a1d80000f79192b5ada000018e68bd65580000062eb3b414bc000026f43d1d2750000075f277aa010000000f08aefe52fffffd921bf5bf8dffffc1015b4c22bffffea8b85af2253ffffffffffffffffffff4c774e217b000002c7062282b800000fcf8afc2ab800003ff37ce60e400000848f480809a00001792a14f00d80000df608228f95fffff4ff80510cd00001536fe274d5ffffff157b0b55a07fffffffffffffffffffde831f5275cfffff597e7d4786fffffedc8f7679287ffff3a46ad07b7c00000d48ccf0f00800000000000000000000226056ad33000007791dc440120000023cd13eb46fffffffffffffffffffff5c44fd7f01ffffee199d082c5000000b8acb1ca137fffff184beb9c37fffffe2f2c317b480000016eed7ba83fffff3adb0c68eb80000426a472e70e00000d5bd8d0aeb000005ba0660a0f3ffffda73a3b14c6ffffef41b6be233fffffcceaa5991550000001d6e2da9d7ffffffb1191ab1c000000000000000000001e42531d082fffff682f35ec53bffffd8edb4bb964fffffafac9d0d535ffffe7a2bc94380800008097b9b12e7fffff7c98006b417ffffed67396f869fffffbb7ee98b81fffffd58f87d8389fffffff9b12b82a00000b6cb52e579bffffffda64eb7320000001148c0ab33ffffed1bf667a9d0000008740b0dd5400003463d2b209a800001a189550e5800006784a4254ca80001506e6ddaa03ffffc61e4e6964500000181d844ccc60000061a7f554fc0000005c93a643efffffff556eeffb6800000c94a1db7340000068955d252f800004ef33418007fffff83413ae0ac800000e75d8e256000002ee4c488be68000081d0c44065e00001578544af5780001478027546a1ffffed89b8e62c0ffffeedef32bda07ffffe766ece921b80000dcc1616116400003e114b9626d0000019e46f4b96fffff9ae53a81b51fffffa48c08115e3ffffd03337cba39fffff4444e0ee9ac00001138bf00fc3000001319c975feffffffcba5211eb0000007c7898566a8000004769b6b1f33ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff9790a8e42a3ffffd87c7cbd7900000045eef6f23f000002b0134ba7c5fffffe95e1ccf2d00000ab158ce669c00000d3139faf5efffffffffffffffffffff3aafa450eafffffcec16c295afffffeb73e9d4e1a0000001763754689ffffb4576e88d89800005f9c629a60affffbc1117fb2fe000002529a0a22d6fffffdf490bbd997ffff7ae45ad43ec0000011f5ccda4200001364f0f2e2afffffef55f2f8e95800009656aca8c4fffffbf6c6c911ed800000000000000000000a9fdff1dd000000ba8c8004a1bffffff9453ed7c8000004b4388f14d80000419a796de07000012ccf2d659f9ffffd5b07814d3d000012312315f7ddffffd96dde7246c00000c5c261d9c50000010e6e19749d0000125d0c8a83e8000010790db374b00001b727e0df4ffffffdfccca6e2e8000006476d9aa3da0000158ef15a02700000aaa9a8b3667fffff7fa746a37dffffffedc30488e4000010adf6c052f0000089d5bfd28a000000de0f6ae1d6000024232ad309e400000ddc1828426000001bcd08e97fffffff59116d7f3d800001c44b18e7c3ffffd9ba5e5e734800001a86bca207c000071a30f0e162fffff89643b7802c00001af5fef3c28ffffffdc0f7f5485ffffbc44bbcf30e0000032c93129909fffffad4416212ffffffad6c36e7be40000044123a358efffff7b8f1ed3e6c000016c55fac29200001600ba9f9db400000000000000000000000000000000000079ffdd6808fffff619a65302b800000118e419b95000006c1b91a9dec0000000000000000000042aa7474643fffff1da2835a5c00000221b733c1ac00003cd443efd1000001591cdcfb8c800001c50e078f4180000075e3a6879c000010c54002642800008fc7d52f4920000eb64b57454a00000a824187ebf7ffffd72693399d1800006f50b0e85f0000022f3c8b617dfffffe9e98bf3b5e000007e6eec83030000030d4171c21fffffd9e5d21528f7ffff060ac654d4bfffff4b5986fab4000006a6aeef6e34000001072e91359fffffeac9e6f2e2c00001b7595479f6ffffff0fdf1a644bffffd1b1fe7bede800009e3697023300000000000000000000021fce2f0ca3ffff8d23b95bd867fffffff7908ae89fffffe81dc60b1d7ffffba345730e39fffff580d8600f2000003fa46a32f39000026b834ae7d7000005b357bde9dc00000ab5276f23900000a26a95a2af1fffffef128d915b00001f920077336a0000066859c2e12000001d5d98fc0c10000260a8dcd3fb800001985900c1b2000010df65d95cc800008edbad23c7fffffe7f92e759a2ffffff77ab6087be0000256354a9ab10000033099f6112800002a8a46a2bac000017c2c63f6dac0000492ba90c9fdfffffbe920cb28d000003990ba3c3187fffff7e2c1d5941ffffafc2773ac5c8000040ce8fc676200007ced7e57b12ffffff82d58911f000002ac201d2ae0fffffcf4cea2173fffffbaece0b44850000038a02cfad15fffff19ef6a8cd3fffff46a002ba5100000490d47e0a06fffffb090e3bdaefffff4aab260c6e500000f2f0cbcd1f000000951ccef5be000002717e83eea8000013b359eb0a3000005cc8d5a5ecfffffe390e47a5fe800009358fcd533bfffffdcf81f5cf07fffee1686caf66fffffc9a94c748707ffff2730cdc0143ffffdeb753fa8f3fffff629b419c00bffffed3f2aac7fefffffc5d2e9b1324000001ee5c25f82ffffeffb07df6165fffff22d9c54685fffffba38140746000000397b8e3bcffffffa93f023de7c00005540104fe02800013272c9f228bffffe7bac4aded1fffffffffffffffffffff5715c02f78000001248a8804d7fffffa6e24cf22f8000010af1fb57d8000026a05d9c10700002acee072f033ffffeae7c732762fffffffffffffffffffff092c0c50fd7ffff77ed26fc20dffffad1d3d3cad28000091793b60fa5fffff7a5ef4cd6afffffffffffffffffffff0a56673f28fffff76c1949aa97ffffc65b75755ed0000041b3ea15171fffff6002f4b18b0000020329c01a04000011080903d40000003feb7824e38000021fb6f7956f000002dc1bdabad80000066b6084f8e0000004f39913c4dfffff66464c5364fffffeec6dee53ca0000000000000000000000000000000000000f9c1b91740000019e0a4203f000000000000000000000000000000000000000000000000000025610cc80b20000000000000000000015ca2592035fffffffffffffffffffffffffffffffffffe025f9626f6000004ea0e985697fffffc3c8b575548000064c18a8dda3fffff90c07481890000004cb68db68bffffe43197f790c000000abe12e579c00001ddd617ffe3000002cc163c76cbffffffffffffffffffff8a93d6167000000033965babe1fffff948edb108fffffffa1d079518bfffff596dadefff3ffffefd93693b88000000000000000000000233d7b0dce0000000000000000000001bb8f6b78bfffff3f17fb239edfffffacc51eb4b47ffff962c9d72f7bffffde75e8e636d7ffff763bd4b8535ffffa4b3b3713bf000000723b7043a7ffffdc5219eda06fffffcaa9588431fffffe2af71be6360000035a676ee72a0000061aa645bcc3fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc6277a2d460000004c545136300000065921df2780000000000000000000003c001f617700000000000000000000000000000000000000000000000,27242910771816512)

def pool32_4 : List Key := [(4,9,true), (4,9,false), (4,11,true), (4,11,false), (5,5,false), (5,6,false), (5,7,false), (5,9,false), (5,10,true), (5,11,false), (7,7,false), (7,11,false)]
def amount32_4 : ℤ × ℕ := (-0x1ad00555e600000d48a5dcd9e1fffffa380416687000007e1bcad5bbc0000000000000000000000000000000000000000000000000000000000000000001494c5d71030000028c5c3b2b9100000a8fdd4e9c4fffff90607aa418e00000cf735de6ec7ffff435b51156f400000c3a32cff6d00000a56351c74a400000000000000000000759472f18d400000212df252b08000000000000000000000000000000000000000000000000000d6eb6486a1ffffffbb0e0cd488000000000000000000005303f2d2ab40000318aa5ecd37800007a3643c15fc000000000000000000000032e2968cfffffef02105ff157ffffd5dadfe3cf7fffff5e58da0137800000c6f83a1ffbfffffffffffffffffffffffffffffffffffe4fa9fe3ed8800000272a4e1bd1000017766150345000031bf880b0ff60000307571a6f0bc0000c75a50f300c0000382887568a280000865c6ff5ee200003f40670e16f80001894c92265ba00008d223c59c9f0000006513515746000069c87ddd2b47fffff31968318fe00000cfe441d62dfffffabb9ea56271fffff2f307b388a80000151fb1b03f2000025dd18e5bb500000c945aba77b7ffffffffffffffffffffccf789f3706000000000000000000000000000000000000000000000000000240f64b6affffffb37829b7450fffff67fcd70501fffffffffffffffffffffb77d9b09423ffffc573ecb1d217fffefae14eab07fffff9e8e30ccb6e800000cc24374da3ffff92492cf44f3fffff161aa38ac57fffff09e49dfeaeffffffc335c0a1b8000012c2967a7ce0000000000000000000016042eaa556800006c88a617be800000fbd00c69e980000d904d076bde00001781b8a487900000003f7fd1ec800000087b35e476fffffc88520e84efffffff2fdf15c1b000000a4d07809ac00001d8ffc753e4fffffa020a268afe0000091266208cd80000019005bba8ffffff524028957affffffddad176f4dffffc50c39089b20000004fa8c9892400000462e5f2e427ffffd0070c52659ffffbbe262a2db77fffea74d552e657ffffe501e7569270000000bf90a85c6000002e08a53af880000000000000000000196f41127e50000003351747639fffff044dcd84ddfffffaefae609d60000014928e0c4dafffffe38c8f46b8ffffffffffffffffffffffffffffffffffffef8f98caf9b7ffffffffffffffffffffffffffffffffffe0fa333f14980000000000000000000000ff107a48dfffff6eb87ade677fffff6851bdc697ffff6b31a36c846ffffee2ae6f4a105ffffbb6abd1d402fffff87374d9bd57ffffdaa1d72be22000002c2b30ff276000007a563b432800000329652579f400000481263dfa700000000000000000000003f5f66c277ffffee491e94a1ffffffffffffffffffffffffffffffffffffdca7192dd627ffffb27d09aafcdfffffa5b0abc1c57ffffe0d5b379d47ffffe81c11fec19fffff929300832cfffffd99db8add7d00000052f66d8a68000000ba4dbb0200000000000000000000058a6d23b8b8fffffaa649104f5400002327e0a81c37ffff88cae7a0bb3fffff91ed0f0ed7000006f4ada3da46fffffe7e6a4a054000000e10a74063fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeff475e813c7fffffffffffffffffffe6efae1f09b3ffff4eb58d6cf93ffffc7af54a081a7ffffaf7cdd115dbffffca745a3e67afffff915346eb5a7ffffffffffffffffffffa5d0efb90fbffffd211d6c2aaefffff42fbf2b70b5ffffd6ae59f80c0fffffc38f7b7064bfffffbad86ec2938000026d7e75d13100002d23c8a3456000006ae29c20feb0000207d23770d37ffffd9dc04c9e1c00000788ed6958ffffff4cd576103dbfffff362d3a2a297ffffde1c46bd87fffffd3086b3493a800000f4f467a927ffffe3f388f6232ffffe091d69d9037fffff4cd4dcf120fffffab892f5cde7ffffe5f304122e17fffe3c9e800fd4c0000031f8a83b8900000853499063ce000050cef29c2d200000efc62152fc7ffffbc21feed44bfffffc2c3fa3b84000000c1d314b2227ffff2cf53ca726ffffffc9707795ddfffff9ce3f3fcd1ffffff0fe4aa0e1efffffea823b987300000a68aa9abf75fffff8d504ec42fc0000783b74caebb00000c48904228b60000acc54ddb7e3ffffeb42d3b6ff33ffffee6820fff51fffffe326d2ccb7600000755d17f46300001181f2abb427fffffc41fe5f0b300000460de2314cfffffcb75383211900000350a0c94bfdffffeeba2174a7a80000000000000000000598c6d71104000000000000000000005081870dd9600000c0a4451f6dc0000466430ff162000005933ece168dffffc27862874ef000001c213b5fc03ffffffffffffffffffffffffffffffffffff670fb84de2fffff3df23a43ba3ffffd541feb596cffffe0b689aa6bd7ffffffffffffffffffffc9c25f58c29ffffce0f3a0102bfffff0b437b2974c00000773100c22000000250e327d94400001b9df597b5dfffffc80d3b60c62000004309b243b90000002ab4b48072000032dfe5703fb000006c559c54283ffffda30670d5297fffed82f9ff4a33ffffbebe65b2c1a00000143a8ee10b4000030fc8d3f5660000072bce93ddfc00002238710b3fc0000079cb6c7732600003073c9122d800001b09875cf8d00000010ca55c90180000004d2d87c7e0000043b47a2840ffffffe508d55323fffff537b7c566b800000db1c3bf09400001ad458bbbab7fffff9cffc0283e000013dd1530d2080000d9982acfa61ffffea5ffac04e4800001061f9e0f79ffffd6c61edae4e7fffffe50fd5b82500003756aaf68f6800007cbd6ebc129fffff6f4dc18bcb00000831cc92e53bfffff5df2a11524800001755bf8c29bffffed9872af4fc7ffffffffffffffffffff86d929d011ffffffffffffffffffffd0b9eb6a47bfffff9a1d7a6d0fbfffff6fbd3ee8ab8000000000000000000003a4446301880000246341a1e9fffffedc47ed3f0f000000ee805a30e3fffff8f2a0e1b8cfffffe8216f5b09c00001735152d4357ffffff8a8db92abffffe0af0e77e5b7fffe3170fe7695fffffde3ecc31f37fffffdf036cdf58800001b7a9532c4b00000239dc647324000032fb8189be1000000dbfba6a46a00002369a96f992fffffc751199d7f00000039c1a2492400000d785309277ffffffece4179844fffffd6f22f6a4dfffffff16acea686fffffd6aa38891bc000009e52373028000003d7cd92a78a00001ed9401abd17ffff6c5041fd857fffffa6b72161d4800030455c558c30000016e804c848600001abc0758386ffffffbd0ded959a0000067e0f918993ffffcb640ff63f8000001a23116cd0c00002e30c2a87ca00000369752234bc00002b487762a3580000e72321556ac00000a2f9328528ffffc4f8fee4e353ffff2c01b39be187ffff69e0ac7ae91fffffcc2fdcadd70000000000000000000000000000000000000984c05aa1bfffffffffffffffffffffffffffffffffffffffffffffffffffc8d8073c29fffffd986c3f8704000009c2d5db7b47ffffdf03d3c613180000b9d8a309961ffffeee754603d0800001359c50afcbffffe8d2e9ebbb700000d723759bbac00001cdc0b00c538000209e34ee99a4000020ca126ef630000078f77139b4bfffff3b3beb39e6000013921b530f8600000283a795784000003c87034b05000001e9b6518de1fffffec97985bf6e0000000e3e25a82fffffffffffffffffffffc10602fac300000000000000000000000000000000000000000000000000007dac912808000000e502abf4e7ffffffffffffffffffff029f180fe2bffffffffffffffffffff6b353b87b77ffffb7cd77ea163fffffe4edd9bb27c000000000000000000000ab0186835800005803108f416fffff80c97d4c994000047b9fd49e9900000495cea0324800003c1bb5f7100fffffffffffffffffffff01fbbe1a3dffffffffffffffffffffd64f8ad7671fffffffffffffffffffffffffffffffffffe89c995f88abfffff119522f39bfffff8d28c2e0fa0000007c5030879ffffff7245ffb79efffffd4c73f103a300000000000000000000004a1d1ed3afffffc6b69bebe980000025ca5faecb800005c7fcea7c5a0000027edfbdd617ffff5197d7c6ae20000154adb119ad8000094b9cd95ccc0000161e163a6410000014e8bf3975bfffffa7953e2a0dfffff37d6e65d1bfffffffc036d29d9ffffffd3fee9eb560000000000000000000000000000000000014bbc7891980000068d728708e7fffffacb1bd1dd5fffffffffffffffffffffa92dfbe9ea0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,40838314543591888)

def pool32 : List Key := (List.append pool32_0 (List.append pool32_1 (List.append pool32_2 (List.append pool32_3 pool32_4))))

def pc48 : ℕ := 0x11c03b00a801200000000000000951603964a0e90000000000000000000000000000e0000000000000000000000000d8c000000000000000000000009000a0000000000000000000005a88c0800000000000000000000000000060000000000000000000000000a8400000000000000000000000000020000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000027ce992213c68acf930000000000004d971a0ba66a4f11000000000000009311fb8629ce0f00000000000000010df37609800d000000000000000001eb65e94d0b0000000000000000000355c8cc890000000000000000000005884b870000000000000000000000080b050000000000000000000000000a030000000000000000000000000000
def pz48 : ScaleData := [(138980,0x6967456f677970a7b7b207f082d7848bf8ef7e68157bb87687e7768268108ff7f391d82e8037dc8308157bb87687e77689773f8688268108ff7f391d82e80373f8686fa8527dc83074e7a190186298f88774786988774786978c82e94685391b6ab80670a85f74184b74385a74184b74385a7538788ec800), (138676,0x8457498577729389f24e07c29507bd8ec7aa6a180083d85b6147876dc79c90b85783f7b66c773168280083d85b61478770a8169b56dc79c90b85783f7b66c78169b579ba6f73168289579e8166ada5371d76f90471d76f9047607e087282070c8339896fba168119497028df8119497028df7af8817e7800), (84032,0xb2091e78b63985a922b197847fc8377857f984078d9097ba7d48c37e27067a575e7c280477e84b89578d9097ba7d48c369e84f8117e27067a575e7c280477e84f8117c38d984b8958ac87f7ba7337e174c84388074c8438808267867a373282977c86879e8858177c88108a68177c88108a6892719973800), (39590,0x6c36e38aea2a7ec823aad98478f7e29488aa6ec9a588278d72d8944e079a7ee83b7af7d27ca7357409a588278d72d8948648e19284e079a7ee83b7af7d27ca8e192884472c7357408cc86185c5c77d07767907d77767907d79467987c38ae75c6907c78e56187b26b49447b97b26b49447b9856773743800), (23994,0x8728417296628605f48508368b576b9f295c60c8c57c49996b57ad8d78706aa7e497ea038559466068c57c49996b57ad5136778338d78706aa7e497ea03855677833971740946606b208968546b461f88774a5b388774a5b3a647f68157518a79146fe7b77b379e8e178d89879e8e178d8988197a17c4800), (18420,0x8008008008008008008008008008008008008009ed9b57ac9fa83378aa117879f98488397c77176bd61364b8546067cd8008006a88765ef8796077b87c78398009588008008e99438008008008008006036c19ad9fd93f6538008008008008008008008008004e097d52d9e3b20683ad361d800800800800), (15644,0x800800800800800800800800800800800800800ab496b77884178358d8368526d29066686e5594a6b54c6958887bf87d80062269aa737ca7ae92e6fa99891b9de966800800a6c5958008008008008006777df7b79898218498008008008008008008008008007d66f3b2074782a90d4e08b9800800800800), (11119,0x4e09529357ca94f4f78a68a76ab7c36477db9115ea7f989a71f9ff7de9927f769185c8c57978d69005ea7f989a71f9ff73b78c8d77de9927f769185c8c579778c8d781b86e8d69007917ce92554092062b8157ea62b8157ea6ff97c80787d6db8619326c47ce82d86179e64b82d86179e64b9ee7b67e2800), (4419,0x8b177b6ff58c94e98c6049647a57ae8009d28b48bd7d65f88888d69737478228b19be71981f7af9718bd7d65f88888d6b0e6e47bd9737478228b19be71981f6e47bd5bb8057af97185d87b9ee4e06507715cb8ea7715cb8eaac190d8da70e8379d39906b15c87a37257ec8867a37257ec88697980a577800), (3323,0x80080080080080080080080080080080080080074694762c5926a88498dc8949a7b205a461175e6818ba6b99d4a6e95880065f7817b772476c6594e0a5c9ef9a187f8008008a297f800800800800800ac3a9093453d5706cc8008008008008008008008008009467aa6f29c06ba85690e640800800800800), (1670,0x83e90263990386c71c6e584e8b06d4878818a1f7f28788d78c68a17be7be7d683182a76284889b69e7f28788d78c68a16a184a82e7be7be7d683182a76284884a82e7d07ee89b69e7157f0b209547546e27558cd6e27558cd7de76a73987877782e78c7577af78f6fe87e8a578f6fe87e8a575b86c8f9800), (1572,0x7da78675b6c693370e8bda83a289f5b208337df94a9f28996b56ce90c85b7247da73d85f6fb7588c294a9f28996b56ce75a7195ff90c85b7247da73d85f6fb7195ff9c18897588c25004e87cb83d9c487487d9b187487d9b18a98687369216ba96b7ca6eb71087f70e87771b87f70e87771b91975e7ff800), (73,0x8008008008008008008008008008008008008008728528825e35a4a5981d6e093572b4e07328a496778e7ae77ea1da5c8009128595a77e39206cb8d5b208ce6ee7a780080075c6998008008008008007415626bc8bfa9e9448008008008008008008008008007a091e81a7dd8606e27e6823800800800800), (24,0x7087647957da74572d64366d78d7b1897a896087ef9ab7798858867188878988a267f7cd6d2a9f9767ef9ab7798858865da79b73f7188878988a267f7cd6d279b73f4e063aa9f9768f88236d594195f75886a83475886a834a5f85e9278f182479b8167769bc79f6d57ec7ff79f6d57ec7ff6b0733704800), (40,0x7026da7db8807886f8ad89697cc9c572c4ef5657d38a56b986264e99284899296f74c81a7ec8617337d38a56b986264e66e8386d799284899296f74c81a7ec8386d769198986173396398fa8a7f44e064c7028bd64c7028bd6a48ba76496662487578398b9599998406f88109998406f881079c7945c9800), (60,0x8008008008008008008008008008008008008008176c28ec7f996a5b098f8818305c74e0797a8873e7e993e7148076968006b0987a5067177f7d0a39b208699506798008005788c28008008008008007cf86a95c8317966a480080080080080080080080080079d7ae85f8368638527a17ca800800800800), (41,0x8d177d6cd93e8518427a3b2094658395f6e58d981377b80e8cc6db7e171f7ae6c18db8ec8a88de91e81377b80e8cc6db87196484a7e171f7ae6c18db8ec8a896484a7088e38de91ea407d76b872987777992d7c877992d7c881191e68393099479e70a6439db8eb6be71d6f18eb6be71d6f18239dc706800)]
def pg48 : Array ℕ := makeGram 80 pz48
def pp48 : Array ℕ := #[
  0x0,
  0x6435210,
  0x12514320,
  0x6405213,
  0xd425130,
  0x9315240,
  0x13514230,
  0xd504231,
  0x0,
  0x0,
  0x0,
  0x0,
  0xe514320,
  0xc514320,
  0x14514320,
  0xe504321,
  0xa435210,
  0x3415320,
  0x11514320,
  0xa405213,
  0x12325104,
  0x1a143250,
  0x19534012,
  0x1a524013,
  0x0,
  0x0,
  0x0,
  0x1e534102,
  0x1e524103,
  0x13345102,
  0x8245103,
  0x13325104,
  0xa214350,
  0x1c513240,
  0x20345210,
  0xd123540,
  0x1f524130,
  0x1a425130,
  0xe312450,
  0x18513240,
  0xe345120,
  0xa235140,
  0x18524130,
  0x1c524130,
  0x1e103254,
  0x0,
  0x0,
  0x24453210,
  0x1e130452,
  0x22453120,
  0xf354120,
  0x13145032,
  0x1f245013,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x10321540,
  0x17310542,
  0x10354210,
  0xe145320,
  0x17354102,
  0x1e345102,
  0x23435210,
  0x15354210,
  0xf154320,
  0x1b354102,
  0x4435210,
  0x7425103,
  0x14325104]
def pd48 : List RootAct := [(0x3120,0x9f3a6cc972a4c88f1a2c486d19b262c162b54a54274c850428301fbe5e9523d78edd3970dd72d4689b353e78e9c365cb153464c1426488901e3868c0e1828416284880608080)]
def pool48_0 : List Key := [(0,0,true), (0,1,true), (0,1,false), (0,2,true), (0,2,false), (0,3,true), (0,3,false), (0,6,true)]
def amount48_0 : ℤ × ℕ := (-0x138b5bf2f912fffffb2411ec0ad8000149aec4de4320000000000000000000000000000000000000000000000000006080cee0e7800013cd965d7e63800001a35df9b65200000b5bd3997997ffff75acc3677260000156c91b39fefffff52f1a72580f00000d3973404b24000000000000000000001e67eb0ef2bffff12906e4e3ebfffff52bcd8199bffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe5ed20d0ceffffffffffffffffffffffffffffffffffffd0a4602ac57ffffab7db7c5fb9ffffffffffffffffffffffffffffffffffffffffffffffffffff0733831ccbffffd1b37bf6604fffff1bb7503ca93ffffffffffffffffffffffffffffffffffffed62ba27ad000000000000000000000f82da58318800021fb02306a0b00004f1686f152440002b8a4a9f0e86000063c9bd5a0b90000018f493a011f000000f4901c859c0000d63c4c9cf5b0000a09c35a57568000223642d20e0400003b3d5a720633ffffee8cd98410300004040c7102c880003ffd4f5e981effff271f08d1c89fffff96ddcf68e6f00002087262016a40000138ae14dd7fffffffffffffffffffffb58e9a688f3ffffd407cee2e447fffe40a0b3ff3a7fffffa678c8e79a00000bb20c73c4bfffff6b59650356800002cb170bfd69dffffffffffffffffffffd5d0e3d9137ffffffffffffffffffffef0dffeae2bffffeab83d9fa0200000028cd899fd3ffffffffffffffffffffe79c26c65e000006ec646de6453fffcfd10580d1e80000271d4b6c7e0bfffffffffffffffffffff7238ddc017fffff640ca15701fffff9f0713acf67fffffc2c655f085fffff2aaf7f416dffffff0de1791afffffff40eaa99adfbffffe31299fd958fffff91176e82800000000000000000000000f6e80edef8000282e0c8be7f600003b6167f8ee500001214dd4e5a2b000047b8c63b0d90000004c028e896a00000be21aa6a0240000fee760f695600000000000000000000458917aaa1200005ae994e52e200001e33ec99a70c00004958486c396fffff82dcb71025a00002bdd9e9e7507ffffffffffffffffffff24218aeeac000000190c48a3b5fffff536b9d6a5f0000013c3d9b316dfffffffffffffffffffd7e9f32d75ba000000328af8e507ffffe35243bfe480000128f32bfdfebffffd629ebca934ffffef3ee907f163fffe2c8273f08ce00000000000000000001a424f3a319c00004b7d6b627903ffffc8ecc32489bffffd5b4c7f148bbffffef802eedca0ffffe786c7ace3f7ffffef82939692a0000b6243c481e6000003beb738a2e4fffff955ee8bac97fffe80eb36419c60000164f7398b87c0000b56f5ee38e20000123ca64f6473fffffffffffffffffffc8b1f18dbdbbffff371af2aacb5ffffd09370cf595c000123d1e44b760fffff52ec9a7ab63ffff8d2499ad56200004d70416653d000009bea87c17f3ffffc6c07e2efc33ffff76634472da0000065543d3c42e0000002aa3ad3dad00001b624b64044000007fe3ce8f72fffffd73985b1ce03ffff8facf775cce00000996b9cf33f00000574314c19d5000042a288ba7687fffe5948a7d26da000006ebf0804993fffffcb97358ee87fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff336cd7eb5cbfffff88735357f13fffffffffffffffffffcec63e4e0d27ffffd071beffd82fffffffffffffffffffffffffffffffffffd09c09f5e4b3ffff22b16c50923ffffb28f9c82d8d0000081296603b7bffffec4f4913ed30000000000000000000037c6bc8f0407ffff8610a0d40fbfffff7f06a508d8fffff43c64ad3893ffffb7b5f62dcdf7fffda59f6d9051dffffadfc1247df3bfffcd6e34358f71ffff992913ee56bbfffffffffffffffffffdee940f8aea7ffffbeccde1f9edffffdf923dc027c3ffff4afcd0905d0000012e71470674bffffdd004d7d3a4fffff55ce2212e3ffffe95baf24152a00005d0de39b588000004c16fbcfad000005aa2e6692f000001bd8ce987344000074655fdba9c3fffeb5b514064a6000032eae944327fffff2e1131f583d00001a68b562e377fffe9bd7a0d6967ffffffffffffffffffff542b374c352ffff3ad7e1c4590fffff8311df8a0b7ffffc324f0d8c1b7fffddead1cea98fffff95e01ef67eb7ffff181dae60c4f0000092ccbad424c0001010f3c83c4c000089546c149cfc00001939bbc3880ffff030bf6742ba8000162c30eea1830000550934ca671bffffa0db135a5da0000a5a9f230ce6000000000000000000004185632c27c0000054ffdd076e100002b2e6da83a480000255efe546daffff0a11eb6c441ffffb8b8edc6f5b5fffffffffffffffffffffffffffffffffffffffffffffffffff56c07537607ffff7df9bfd3d94800006282d91f393ffffffffffffffffffffd131e5be3edffff8f97bd146af7fffcb04eafc0cd0000013ce3df60617ffffec45c9cd36c000036c63d5c2703ffff481c616c62dffff00ee54cd7847fffff047a9281ca0000c2f97facda3800027be13b0e43dffffc5b6a2d2f50ffffff4362e0b79bffff73ae873da307fffdcea9ea806f0fffe9b118c111658000292be2c283e80000359be67f7788000096986073a360000c581af778d97fffe04d87542c41ffffcdd8cf758cb800004659c11889e00004fee82912d5000006a48e8a5195ffffeaad6c5afe2ffffd5b1191e91e2ffffffffffffffffffffea467e96091ffff8b30adaa8073ffff266e85e9b9dfffff25f39b314d7fffd00f2cbe676d00002e000e0a6a4bffff85e66d6e89bffff14eb0d1a52b000004f08422ad03fffff20e5657594fffff34c90d983a900000a0af682c6cbffff6a451a3ee34000002034fc9d7f40000452eee89979ffffc4adfdf251d3ffffce8f8148dee0000179e20b7e3abffffd28e75bcd6c00000ec6584257ac00004bdb586257a000024d8010854bbffffd12adfe9b1dffffc29dccaed3f3fffe32c39ea241fffffbfd0e141d6bfffff1ebece4f42c00000879c6829ef40000000000000000000439b710f0da0000019f60fab2de0000931f7607ade7ffff090c095077cfffff537ac7a087c000036b067f55e50001116975b7ba57fffe3d08731795cffff8de87b1cea2ffffd6141fa12afbfffeb8865a5a1b1800002eba741cfbfffff244487314cfffffc9cfa3c0702fffffde7b92eeaecfffff2663cef5e1bffffe28739d3d49fffffe69c9494fac0000110beab2b443fffd958762e5b39ffffd7e3671bfcf80001247199f4b7bffffd28fe02953e4000153ceb9cb0dc0000e76ecf1ea1affffe537ee03788800007c0e1020633fffff16915f2d4cb00001c2f51d3d293ffff82a3f505b28ffffd8371a3735d7ffff7aada64aa380000142fed204e17fffbcd47033448fffff9f37b1afe783ffffa70dbe74bfb00000fa66c6b2eb80000000000000000000082cadfc4b95ffff0e205b3d98bfffffeb2958d1abbffffd5da8f2003dffff5d0c3254c9b7fffeb15b70efbf30000000000000000000000000000000000000000000000000007c7be264418ffffb0a110704e6bfffe7c5bcb9da43ffffa0e645695ee7ffffffffffffffffffff2de342c74dffffe5b7f36dc47e00006f56d3b9315fffffa0191e3215600000804a3f05cfc00008ef11f6e7b0000089f0075d4e380000571aaa334f5000025c273ff95540000bb40e354e2dffffc9d53602b41800001324951d98600000c5b8878a00fffffeb157e40ac4fffffa571c5c866bffffffffffffffffffffbe63e41e3afffffd4850aa8bd2000000000000000000007a8b7be1e4d00000000000000000000c4fb491003e0000641307415c700000307837dc2de000000000000000000008e0b7c6110200007adbe787e8d7ffffadc7bb1e38dffffaee00bb14844000090737e7a7c2000027d6efbb9ec0000021a46b2fa97ffff9e413d7e263fffff9155b64fb47ffff4e6788b75cd800000000000000000000000000000000002b06dbf478a800003a0f327f73a00002a42e04c9f1a0000c294c73cbee000008e0d940a4b60000da0db4ef87a00000000000000000000234b16006e90000000000000000000025e0bd52bd200001e09e655791d000021eaf7cbff8fffff87639ef7b1e0000459804da0cfc0000aaefc3929d80000c7ab638b33080000000000000000000492ea6f315a80001ae07ec7a9aa00000f7425608398000079d17d7fe200000005d92ee4ef7fffffffffffffffffffec7ff35a349dffffda8c4526b3a000019f98aff635bffffe1655c2ee51ffffaacee247600fffff3c91fd57d34000000000000000000000000000000000000000000000000000000000000000000000000000000,60792914927495674)

def pool48_1 : List Key := [(0,6,false), (0,7,true), (0,7,false), (0,8,true), (0,8,false), (0,9,true), (0,9,false), (1,1,false)]
def amount48_1 : ℤ × ℕ := (0x1d8e55858fa8000063030c08dd500002e4cbf4b3ea80000689fc9e7375ffffeee10eb6589c000036028ab5d9000001416ec63d91bfffffc4aad7931200003b20c181a5780000485e6000016fffffc4964538d68000034de34a937d00002a21cca6d6fbfffedb37d435fa400001c1b4bc61603ffffa8b463eab18ffffff6ac41c93d8000081bdf4c0fc0000000000000000000000000000000000000000000000000000000000000000000026d83a7f854000028c755c475d000014bb3e48be88000018a88571101ffffe3c8f37256ec0000b6c197e14c90000205c36f8328000000784f5d4247fffffd87c08393cbffff7a04c6b765500002630cab34a480000e23016f416e000001a60825b52000000000000000000002d11804be4a400000000000000000001d8b4c07150c0000f5a6843f20c00002f9ec9bbfc1400006b5280bb7d600002f26ad989e5fffffaec45a31d2800000a469bd15157ffff79e915ed1bcfffffead60d91ebfffff8a42eede918ffffa7b1bc9a9ccfffff75dd6d16bbbffff76559289da1fffff4b033a49762fffff3d25c204e400000d9e9b1ff45effffbc7e5bbe0f2800009d168567cfdffffebc6d405d0a7ffffe63d3e81eb100001f171afeef67ffffff9112db9c0fffffffffffffffffffe3adbaab45f6fffff6d5047d65ffffff2ce0c4b8783ffffffffffffffffffffebbc165253c00001cce6c8cd180000026cf14c1a4300004b3414ada2ec00011ec1cba8deaffffef0eb3cc1c9bfffede39b1141b300006643b3bffbb800013b2278afea200001fef702578c00000000000000000000086a9a8a32200000586bc1f030400000746ca2bd147ffffdbd00f528dffffffab942a86374000000000000000000005442d8419f7ffffad61a147d40000000000000000000000000000000000000a16276c1930000022b83432e26ffffdcb5aaa20344000062c561c1133fffff3564d43b137fffffffffffffffffffd999d70b0c43fffe4b0349a7fa8ffffe7cf8ea06523ffffc7a72107dd700000186f7caa1cbffffb79909b1191ffffeda2b8f65b4c00008bed20742bb000000000000000000000000000000000001b6da0fda260000020810834c3b8000133668366c9fffffcd66cab109e00002fc35914d17800005af60bab882000004277336a1940000388ddda1150ffffe15af6bd820bfffffd52d75a7ea0000007ae3434efdffffc252cffdb87ffffffffffffffffffffded9ec886e10000054a321bf17bfffffffffffffffffffd9b59c436b63fffd6f8a858210200007a3a8e4b352800000b6e2fae457ffffe555cd616d5000000e695622440fffff265096cf4bfffffed130bc748ffffffcd0479f1267ffffefa27c8696dffffff3d87f86ea7ffffcdbf8d8e6ba00001045f66e1a20000000000000000000034df39e88147fffe3f29ac59d6700002f9354cf2ba000000d400af47fe000018453708be0fffff38fa5eb1bea00003e8a05d32307ffff4626bade1160000144d065bd848000012b62fc90aaffffea96c29ec2f7ffffabb5761a94e000008dec648df5bffff31418acd60c00001d8672736e4800000ebef8d8445fffff660dddbf6e7ffffd376a447069fffff9aa05d30bbc000000000000000000000000000000000000000000000000000000000000000000000000000000000260bcc8a42600000ae4a20f04eeffffcfe4f456ea4fffff5211ad74946fffff7bb93918cfffffeff0dcc62a92fffff2fe1390faac00008504f802d37fffff8bdfa353ff000014f9b9a02dd9000070cca61a86f3fffe042fa590a0d00002483e064ef6bfffe48fdd44512200004d14ff3ea858000035ecf11396ffffffa330eb7ba7800003d1b37309b9fffffffffffffffffffe26eee8d5a3dffffc7ceaed940abffffd850328bb55ffffac1e3709042bfffffffffffffffffffe0dc58a13d4400000efcec1bb09ffffa9a2050cb797fffea16ce053779ffffdb1e370fccffffffb7e5b303cbfffffc13a912cc147fffd33105cdc93800003432ddb92b4ffffe4dc990b1182000023fb2857c3080001009d6c3cdb5ffffa1df0e2afdbfffffe285e08a61e00005b9552b257240001a70cf2fb60f000025ef8cf15d480000cca8b48b33c0000262cbd026eb800001c6bf8ae97600000b0a6d9e91480001a3068d785bf000064c09dfcf9e80003d329f73529dffffce32db9967c000007e86560e17ffffff11ad774d493ffffe6fd096fe9b000008c70cd0a467ffffb49a1005229ffffbbcf025d286fffff1fb50ef58cdffffdc62dcf0b3b3fffff3026639e9a0000395ab53763680000078ffa9511dfffff32813ac9f00000001d81a7c63f0000108948941b840000434643300a8ffffdf88be8ba16fffffcdcbd760d1c00000000000000000000000000000000000000000000000000109faf5c1c3c00002feaf28fc35bffffa48fbeb79f7fffffffffffffffffffe7a36dfdc19000001b3cf1d5e163ffff859bbe97576ffffba277e15d0cbfffdb29de65e628ffffdcf6191c06b80000b3375a6e69800000c4367ae974bfffd31f5bb8fac4fffefe4de38707a7ffff777a44fa1900000109862a16667ffffe36e3f59044000011364b42a8c00000e9e8f8673fc00003d2a65701d100000648083911ddffffd6a717e19eb800000c47ccf3f3f00008e850f99c057fffed8863a01cb7ffffffffffffffffffffc222e76c90e000003f00cc2162800000000000000000001f1b47e70d4bffffa61a6410d9500000000000000000000bbb5ccfd2b000002e0d1e89e1a400000000000000000000d805ef75487ffff2ac4430fbf00000424f071bcfe3fffea1531bf0d5affffc7371be63b8ffffff4209f75445fffff20d2a752e43ffff292db9cc6ff0000189278d07338000035eb3c5e1f1000010b25e993763ffffd100475ffb3fffff50f7c1f8e3800001c89c15f253fffffb1c11f68f4fffff718a18e847e00000c4b2d15ea18000017e7c5cc785ffffed1f60c32b5c0000724f6bf120a0000249256cdc1e00000010b386b5f5ffffd0273eefa837ffffeff79ea3d9fffffbfe393380d4c000000000000000000039094129983c00013329280bb4900002077d75ced77ffff4b55cf6df03ffffc4fa6af3dd13ffffcd287672cd6ffff968f903a2da800017922e0ceedb000000e5f60405affffe6f9f8400065ffffcc842de31ff00000b4c52e76b0400002e6034c749c80000db5c3b4289400000d59a2eacbe8000076892b45cb20000000000000000000055dae21c52800006c70196397dffffe7040699db2dffffeee6c54e0e9bffff66911e27fce00002361bb2ea430000170a2ca199f5ffffccb8fe502a680000d80a84e20de000011c508aa3d9000011d2f86ca71d00008abdfb0b166000016776b27e3230000154cffb8dc0800007b92a11adfa00005f22477c9177ffff3c268a7998c00005ebfcb88720c00018e93d9c866affffcf6124c665480000000000000000000295d014b48140001552dadc0b7f0000071466b8ce5ffffffb01ba413feffffefd1c45c9aa7fffec19107e9a890000000000000000000000000000000000000000000000000018c49401715100004f130b46529000003dbe0069c8700000e3d014196e0000000000000000000066e41cdac5e40002652e8aca56dffffc4e774db9547ffff523e266d723ffffea25e3dccadffffff8607a76d5ffffffb978c2aab17ffffcb76e968eb8ffffe4598ae62143ffff7ccd422cd52ffffffffffffffffffffeac0efd510f000007e94bd85d53fffff8cc27081f90000000000000000000000000000000000000000000000000001b5cd523b19fffffffffffffffffffe6c4d5764c17fffffffffffffffffffefc254a141f7ffff9073f02ec56bffff869ebfada397fffffffffffffffffff83553b116c7ffffd87fd193f607ffffb8da650798e00003a065e14cab3fffe1051197a5d600000fffb21cc3b00000a315663f56a00002c9621d2f130000072d34b06f13ffffe04d6f962af80000288dcea756efffffffffffffffffffe6a8f4935a1dfffff1275ffd1e7fffffa7c495800dfffff98a74b219ae800007bbb255a23e000003fc0f44e5cffffffffffffffffffffffffffffffffffff9d833ca92bfffffec360a32d0effffee6cab49e225000000000000000000001509a249586000000820996b3180000a4e26e6a00b0000310803b7bfbfffffe705581adf700000064e583f73fffffccce9c5926800000b8a52a23720000097bc057b17600000cdde6a4ae8c00000000000000000001f6fffc8f0ac0000659ac5ab5e000000000000000000000237f273c8c7000000000000000000000000000000000000000000000000000021838b72e400000000000000000000000000000000000000000000000,32413391138457450)

def pool48_2 : List Key := [(1,2,true), (1,2,false), (1,3,false), (1,6,true), (1,7,false), (1,8,true), (1,8,false), (1,9,false), (2,2,false), (2,3,false), (2,4,true)]
def amount48_2 : ℤ × ℕ := (-0x269f16e6298100000efc9f33b28fffff902fa91bcae00000000000000000000000000000000000131ee487542800000853201b81c00002ab18206a38000007353695e303fffff93decfb6f2fffff6bf67d17f2c00000f26576a52f00001b7766ade6b7ffffd45b3284b6a00000015cecbe0a7fffffff486622793ffff691ecee4745fffff9bd7932260bffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffecaa5c90aa1bffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffa532cee37affffff002e435d0efffffffffffffffffffffffffffffffffffffffffffffffffffe2d1fa112dbc00000000000000000000007ced5fdaffffff3ffe7cc5ea000000b7f456a970000111a408ad7b0000002ccbc5d89e0000014e24a1adb000000a6458cd4d28000035abd799545ffffe0041cb07bb800002c26ba2fced0000003ade221498000017ec337f3fa000000e0ad5cf78ffffffabc15a3bd9fffff753a617c95800002bacf4934c0000025621786852000003631d0d6715ffffe167b39ab927ffff3e570844e6affffd9dd8f0e73fffffff27e955c069000000000000000000007a4abe6bbc3ffffbf20efb80fa80000fd86ba7f433fffffffffffffffffff88ae770cbf3e0000000000000000000039ffd9936f6ffffeadac27d6827ffffc806176e782000010ca73c698c80000e1eab7432e000004e05ae269733fff827de2a0c6c6000037100ccb1123ffffffffffffffffffff331697603cfffffffffffffffffffff944618fe903ffff9cd6cbcb8fdffffffffffffffffffffdcda3f09baa000007de1d9a453bfffff9ef382adf200000000000000000000000000000000000460037371b6400039736e49c740000075b05155c3300001058056cd73e0000574fd2f6929800000d89822b3ee000031e55cd70c8000006de56d8ee7f00001e3016ee65b00000dfbe6576fc80000550b464518fc0000f6288df284600001ef40f61fdcfffffc3c73df15dafffffd4bc03401b3fffffbd57b397effffff0371dc6058fffff3dbbb000c2fffffdc6acba9cbf3ffff9db7ce2e91ffffffffffffffffffffdfff0c78e72ffffffca62afbc97fffffeb5c3ccbfce0000340b8cdf20cbffffe5c9ddad1f8000000000000000000007609c1ba1d000001426aaf1e8400000290b0c128a6fffffc5183600ae000000b6be66b8bbffffe841a6892d300000cd8f31d8b6bffffd2cec65bdaaffffed468643359e00001893c61a572fffff73cdd8e4dd00000360d45c0ec67ffff555115c4559ffffd5964d6079e3fffff6487e79ec1ffff8c6539e55b43ffffa4a4764a587ffffe9886708a0c7fffff5988399cebffffedcdeee9e0b400008ef7092d37a0000096f104ba41000003d21199d6680000a11e79ae8e2fffffc185ac54477ffffc793e73d63900001c479c8b2df5ffffcaf67f36c558000012e589159040000164924869db0000059592b1dde3ffff8e5e681e229c000035db2fb76f1ffffd68fef7b78540001cb208e63924000029835ff92da7ffff0107e3b4d35ffffffee235224e00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005294136b36000001067f47be5e000000000000000000000000000000000001a7475e8243000005fbce6bd73800003950ba4b9747ffff8262167422d00002a0d3b7df9c0000000000000000000012bbbb8ef99ffffff15675a082e00000c839461d4d800003184d6b666bfffff53fc13f9c040001d9baec894500000075470be942ffffff884b696dbc0000456a332c65a7ffffffffffffffffffff007cfccb21800004c734ba4dffffffff21ba770df800009a5151c65900000300e0fac5594000060a717decba00003cdd68855fe7ffff639f45bc1e80000679d89888ad800023d0f3e64040000067da5514a790000218574efc3e60000abb0753e7d14000044aeb939623ffffff56b32371abffff10eed4930000000028b787d36a3fffedeed4747a17ffffefbcd39f8867fff968dc84f1febfffedb72d1fb4fd7fffd168607fb215ffffed6443889afffffac8466f8d113ffffafd482288f87ffffe0f99f90f3f0000242e94cb88d7fffe64051273bccffffda20e27aae8bfffd5c7014b28d2ffffa991615fcd8800004c145e49727fffff49c1efb5cb7fffe43ef0abe3e1ffffea41a6a07347fffffffffffffffffffe2d84fa5781bffffd40332b10c2fffff01d09b7f93bfffcdea7f7a78effffeee1c8bde7d67fffa0bc4b2b2ff5ffffffffffffffffffffffffffffffffffffa49d2837a000000302a2e51fddffffb6072eaee8fffffffffffffffffffffffffffffffffffff74548c80ca2ffffe4c6101b10f0000082716275f5a0000480a87ac9c400000b8dff23219900000000000000000000cd2d67f0031000076310a52b8ac000048e456cbf070000a976fd1b852800000000000000000002514380f857ffffffffffffffffffffc3f52daab7c7ffff5b8e8898d4b00000cdc823acfd000007a9f36e6485ffffb9719300e858000014620eaa1e700005acd76610ba0000062b183d372a00002a6b7d8ea78bffffee53e53ba5b000057b784a94178000000000000000000028806c6a6d0000010575e834f7dfffffffffffffffffffdc53d9ecb639ffffd7d39f807433ffff5baf32d4975ffffccae51dba6f000014c2e761908c00002b0cf7ed2e3c0000c03bd968c54fffffabe4c8a54440000cf5f4ef90f000003e452b40447c0002b7e90a96bc600000a7bd4c27c8c00013ec5399cf3900001bc69a6cb34400001f07bfc6cbc00002b683cb91303ffffdffe163c565fffff8e67450df63ffff5463b8bcdc9ffffba502d44f097fffffffffffffffffffedb8b6514d57ffffd1f898c21f2000055b494de9d580000bcbb395988fffffa8ccf0e36dcfffff19a437b4dd000006a504c91a683ffffbc7e2c6857dffffee21eaec9d2800008e72435319a000021cc5ecb0ec7ffff5414094a88700009f50b0b6caf800004027b6dea3a0000e064e690111fffff0f193d14ac0ffffa263e79a3c6ffffff4ee5dea2a5ffffdca64623253000004acb0af0528000069be7ebd3647ffff7b05362662e000059c83761b91ffffdfa167995f05fffff44922fbb18ffffe9d96d1b8a81ffffc4ac1a1ada1bfffd0cb7ab9aa35ffffe31aed8d587fffffade34cc743e000006abd7f69564000140530511858000047d2cd55e12800003f68c44aa0a00001159b5c294f7ffffc35d6514c2d00001358e04dcbc80000424bfb02a8dffffccdbfe56e837ffffa7fd0b75e4a0000048363753b4fffffab83d67d64a000017133d217d2bffffcb6731f4c9000002ceb410b62b8000016e1aa0d08efffff7e190e17313ffff370ec540522ffffffffffffffffffff7167912e450ffffb99cadc6cd9c0001ba0584509e0000057191ab1de3000013e8725748c1ffffe5ae1da45b3ffffe87e1d23cc04000030e5bfd84d57fffe1c308f09685ffffb29fc6220768000000000000000000046250e83518000053c36dc6f6180000fe64b7784dc00000789a06415ab0000b24efed6433800043e8deb9bdc3000049dd73b6152800000a6d219c389000006f3bbbc25abffff60f8595d41dffffea2c79d075a7fffffffdeefb27affffe8a0f9508f380000000000000000000000000000000000000000000000000000e3d66c7ab7ffffe5a29742121fffffffffffffffffffffffffffffffffffffffffffffffffffb26685d58af00002aeda615e797fffeafdc88fd66400000000000000000000686fae78a37ffffe5cfd6049c90000021634ab153c00004698b0c39d040000cd254fa68f10000492296fa301800002fa166d2dc9ffffb4556bad338fffffde0b97423efffff5feaefdbdc77ffffffffffffffffffffffffffffffffffebf1cbc7ac38000009e2ef28488800000af8805ef9e00001f6e8c6001680000f5ad80b18a00000035d78453488000000000000000000020793d203e27ffffffffffffffffffff88573c49617fffb6d43a2005c8000018e44bb9492c00000d0d74e6f51ffff938c286d4de7fffef1f412b3239ffff6cfa85e4b6e7fffffffffffffffffffb3db20ceb89fffff59c9b90b517ffffcea783d43ea7ffff979e114bec0fffffffffffffffffffffa03ac2e18e000017ac478d12e0000054c67f3060200000a6d96751a17fffffffffffffffffffef914048c297fffff9bccdc03e6000000000000000000000000000000000000000000000000000000000000000000000000000000,60233853036959848)

def pool48_3 : List Key := [(2,4,false), (2,5,true), (2,5,false), (2,6,false), (2,7,false), (2,8,true), (2,8,false), (2,9,true), (2,9,false), (3,3,false), (3,5,false), (3,6,false)]
def amount48_3 : ℤ × ℕ := (0xfc9d9aeeb7c00000365f7e3286ffffeda85b37a1b8000000000000000000000000000000000000d6c8bd9e27fffff7c95c9ab5ffffff6025191463b7ffffbb4b507fe51ffffd247b242340000005749afe86fe00001c22e6de5d17fffe691e0bdab980000052fa7c4c9ebffff57833bcdb08fffff29a3e935b580004cfe7d6a239a000000000000000000000000000000000000000000000000000000000000000000000000000000000021408f09830000000000000000000000000000000000001a727b6f68a00000ab13093f76a0000000000000000000000000000000000000000000000000002d73fc777ca000023201354fd58000007537726e51fffffffffffffffffffffffffffffffffffdd4024b25210000000000000000000009b6ccad74cfffff9e4941b8913ffffe8c6be05996000005215c57b3f1ffffc2134d708b47ffffe61c26a36b200001bf642d27e0000002a019671669ffffa8cddd7d3a4000000ec44d318f1ffffd44b20198f78000012e3e4622d9ffffe186473bd7affffeb4f0132b1da000010196a7056c0000051489dd9ad4000002ad35c78f7800005b70db1a73a000004be48e1e72fffff93dc3c488ac000007e07513594ffffffaf4a2ae4edffffffffffffffffffff89793c4d9b7ffffe8c7e8a19777fffe94bc6d2720200000000000000000002061840ea14fffffffffffffffffffff46fd1a831edffffc98ed27cf758000027ef2b79db400001219245b5f080000093e93adebdffffd61fc55300400001b1683ea4d4dfffff7b7920494f800000000000000000000000000000000000c49e43c5ffb000000000000000000012b7a590c4ee000037c2cf8d0dc000000000000000000000927c1520ad000007bdc31cf9660000017c70c8ff7000000000000000000002921d3727edfffff870d53d9f3c0000137bed23aa17ffffe8975133bc600002cd2b8fd34cffffffffffffffffffffeb6a3a40b397ffffdbd17993421ffffeceb198c951fffff12d991567f1ffffc75ae77e7778000075e0cb31d77ffffe7fec137a5d800004c8640950d4000000d69468e64000000000000000000006a1a40cdd8700000000000000000000000000000000000060c6df48f280000000000000000000026f9dff9c93fffffffffffffffffffffffffffffffffffee09dafa14e80000000000000000000000000000000000071b0ed23288000030e21e61f76fffffe86655c524a00000cdc1e66b9b80000138fd9285f7fffff9b29de2336fffffe1349621b59fffff7a2a494aa080000805e53bb42dffffb0b79599034fffff76720de452200002cfc1a8317300002f960feee702000012db00d35550000000000000000000009e4850ccea3ffffbf89549721600000000000000000000000000000000000445a0c206828000004ebc17297c00004a920e8bb680000055d7f76c6bc00004f146012c05fffffc7706eb617fffffeb16f1507c07ffff90dc8fdaac600004f5c9f011a58000000000000000000128bc30071f8fffff7d22286898800000df8b6d649f00000b478ea42afa00000e1cb0b3191fffffa7918e465380000039529213807ffffb9776e92ff9fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff070bcead762000003b20648a6f7ffffffffffffffffffffaa0ae82d5800000768639a486c000000000000000000000000000000000001ae417348ca7fffedd5b96e09cbfffff4d69af5a91ffffeec19facfde400002ffad44e7820000000000000000000008891bd11118000001db78e27c2000013bd3dabfc0800004f6466d1db20000051a6d17248ffffd4637a635e9600001348299dfd080000854b9ebf7c800000d524e01e1c8000000000000000000003595f41d5a0000137d2a286ae00000224b4cb157a80001364331c8166000026017c1af48000016d353e71e7200000c3bd4a75287ffff6a630303ddfffffbf91b0352d07fffff7c021012b5ffffdb2042162dd800002c6aef88406000032cdba19d1afffff9c9d64096de00004e487a81b9700001594158e4f5ffffff1b08431a360000026fbb5669de00008b8c825a4e9c0003e8c6d70921a0000b68a2c8baf37ffffa2a0c9b83180001afc0a6fe3b300004bc0b38ca40c0000403a401f56000000a97e81e0fb400003cd61de3c0b00000bf2ec082798000043850a0e4c10000076db4e3c4ca00003c7944dbd6b80000045cb5a5dce000013d983b7970000001f5b25eec1bffffb424c3d8d89ffffffffffffffffffffe58f17aabf98000003f81cc9f1a00001851ce97abdffffeff6139c62ca000018396a53d4a80000121dfbbd187ffffffffffffffffffffffffffffffffffffcd3be5da96800007a53c4ea2bcffff48d989f1ca6fffffb3c7f3cecd400000dfb45fcdd2bffff9278c2a4babffff8863dcf83e67fffeb37230ebc3bffffefc42413720fffff70bc2adbb39ffffdf186adff6000000919383594d9ffffe88b209ffe1ffffe0dbe1807d93ffff21eac73b637ffffedab5751ad9800008893a9a85b1ffffff467bea7a91ffff671cda63a4e7fffda6da555f0a1ffff4ba428b05fa7ffff2e71abeac25ffff9ba9d2c4fee7ffff2aea7339b4dffff7001310b2aeffffe8bbee5dd9aa000041df8a081c9800001c6768f20e6000009b3e25c90d8000000b3297e3be000050df592a5a500001a890ee63d24000000000000000000003ac788ed41c00000c9fc3183080000131097ea7dabffffb3e60c7c9bc7fffe2a01821f0e7fffff560b20b5cdfffffadb64899eb9ffffbdd3ba3864d7ffff3505b25298a0000391397b8116c0000aeaa344d91600001ab07e1519900000914a0385498000008b65b9f70bffffffffffffffffffffd746b05d99b000000000000000000002cdf1e3c4aa0000090fbcae177000001203412cc390000000000000000000021f2a02e271800003653fd9d6b2000013b5f13c8e6fffffec166f63328000014911b4a1e8000000a714d96da800004a4a8f36c96bffffbda4d51a8cc000034250292bfe8000027b30fe2ea600004a8fbe9d7e7fffff5d20c69b740000020d2b4ba70a800003867295961a000007e3155543ffffff7df58df5e0dffffa91cf2f9c9bffffd72cb8cc8d2e00004fecbf868767fffe2645ed19db9ffffa0c920adb8d800000046e840df200003249ec0d1dc80000c0d3864a55e00000102505e9d8800001ee4cfe99c400000cefb95e81100000e60a943ac6000000000000000000000bf9e0e5f837ffff81074eaf9fbffffd9a83a0ca7a1ffffaab85596d4a7fffe98b347b42b1ffffe9fad2ce826fffffc41cdfa43ed0000aec72faa44a80000d23289a3a1bffffbd06c7c57aa7fffedb79025986200000be2e2a82b280002a6cc57ee99c00008d643205a377fffe80e00ab2963ffff9d335ba6afe7fffffffffffffffffffffffffffffffffffddffdd6c703ffffffffffffffffffffedf33897555ffffe9e99deec457ffffec8dbb1196a0000414b384f77e00002a001ebcfaf5ffff9f4840d4467ffffafa0c1164c91ffffdfe865e41d8ffffeb65e48c37edffffef889923fd97ffff9fcf9246a17ffff45bc4d10e98ffffb106957b8d09ffff72a3b11fd32fffff9712cbbe4ffffffdb7f5a9aae17fffe3da00c400b5ffffeed4b9d2585fffffed6b8a2855e0000017cded8a3d800003a68779c4cc0000065a1b139eb3ffffffffffffffffffffdecb3b60e1fffffffffffffffffffffffffffffffffffffffffffffffffffec679426626fffffdef410757640000000000000000000018aaac820fbffffffffffffffffffff5f2f0e559a400002cd5c13ec3abffff7eb82b16e79fffff0fadf5a64afffffdbc9de8c5bc0000249d6aa51d800001bd9e9d1a87bffffcf238448cbafffff9e60078b3ddffff95a278f854e8000000000000000000018f2ea6c415fffffffffffffffffffffcc0508b1388000000000000000000000000000000000008622d2af6a3ffffa474b92242e7ffff870752ce70200004b4af159ab200000bdd739e6bb1ffff84a2674ac2cfffffa79bc449535ffffe17b0f05f9affffffffffffffffffffe408b04bef47fffebc307457805ffffb134a7175aefffff4ae777dc735ffff9c236c8ad837fffebc0135e1eb7ffffe727188e9a7ffffffffffffffffffffee75febaca4ffffee513f41789e000001befe9fff87ffff678d7f5bb2800000000000000000000000000000000000073856f84affffffa926e3c61980000038326416aa000000000000000000000f55fce313e0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,67229415623437064)

def pool48_4 : List Key := [(3,7,false), (3,8,true), (3,8,false), (3,9,false), (6,6,false), (6,7,false), (6,8,true), (6,8,false), (6,9,true), (6,9,false), (7,7,false), (7,8,true), (7,8,false), (7,9,false)]
def amount48_4 : ℤ × ℕ := (0x22f6024de97fffeedcdb7ea6adffffffffffffffffffffbc4b5a1a2f3ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffde07f70e8557ffff6e7f26030c400000f51c362fc300001e4467599cc1ffffff07f38b7eb80000552a737d5c1fffffcee6a9cc07c000029e3f4e36a00000000000000000000051d371adf5a000000000000000000000000000000000000831ff3deb98000024a228c8ab600000314c1d2453c00007951cb7b0fe000010fc4d8a05a800000891f0ee250000017fc207536fc000053b6fbe3d1900000077cc9ae4500000000000000000000078766d5d94800000bb2776979ffffffe47c52324e0000001422cfe071ffffffffffffffffffffffffffffffffffff4a717859f43ffffa8823d22f1a000023d9217f5ca7ffffb58193f8b6effffecfc723b73b00000152e466929400000f3e0faedb680000099bf1e942f00000b0a85a59b57ffff7603bafd5ddfffff1636da2c7d0000009dfbcbcf6ffffff0f547a9e94fffffff468398925fffffffffffffffffffffd0c32b7c1fffffffffffffffffffff693ed55f8b1ffffe5b59fa83513ffff7f96c8b1cca000000000000000000002fe963263207ffffffffffffffffffffffffffffffffffffffffffffffffffb898f4a151500001fd8da7739b000005f0320cf30800000000000000000001f821b22dede0000003792547ff8000107a35eaee42fffff108f860697fffffd3198f6edfdffffce2ca6dbefec00009d509028093ffffa5eff7bb90f7ffffca39b001b59fffff2bd6360c94800004cddf7ad33b0000162eb43bae5800001f55d846ce000000c282076ec43ffffdeb47f5dccd000000a5d79281880000119cf8fcd67fffff8319740742ffffffc2a85501f80000000000000000000000e42431f21fffff124de1fae23ffffcb52fc03e77ffffffe22eaae16ffffff7296c99181fffffe5b729af257ffffffffffffffffffffd25f45422600000996937d35c3ffffe995345157b00000085007f705200000788fa14c6a7ffffefe8273bb07fffffde38b31758c00000160608e70a00001074978cb1c0000000000000000000001133457d47fffffe667861812cfffff8596104e43ffffffa8f5b810f600005fca2709284400000f331eb10ec000000000000000000000000000000000001e368b290da3ffffffffffffffffffffffffffffffffffea79ae22a165fffff799a174038400001cef7cf9b32000009540d7bf967fffffffffffffffffffbd91272d3c4bffffaba718361c5000009babbe50787ffffa90fc89eb0600000c054b7f91cffffff450c59327dfffff74b731b7cf7fffffc7186db3e9fffffc0e16d642f000000000000000000000a2ad1ae0283ffffffffffffffffffffffffffffffffffffffffffffffffffc5ed36e3c0dbffffda3a19e874cffffeb6a069ebc9fffffed65c635fbdffff0de22000001ffffe7cebeb19ec600006d83e546be1400004dab9b8a6aa0000120e48c49fd7fffffffffffffffffffd27e3cfd7d1800005ac65e844fc000038d45485b1f3ffffa63ca5a7658000014c221203543ffffe1daa07f0f2fffff60592301ad000000000000000000000000000000000000000000000000000000000000000000000000000000000001085c52782800001422e4e3854000072458aa1e8640001b61a35be550ffffde176c100537ffff92234d4b9a100001ae892bf43f3fffe5beb99d3622fffff041894ac09800005ff7c4cc940ffffd9bc84bd6cb800004adc449eb96ffffd7bcf0db5c1fffff16a600f49d5ffff93dc18b950dbfffffb9b06085e8ffff9e765882feb800013dd6b8f723a00001e559b0e2bd00000f4583be08b5000014c0a925757400029888b9996c200001076a074095000000000000000000000cab0b3f1b580000c14b045e94fffffd15bcbc9d53ffffd71dca9e244bffffd09f3e527b27fffc596550fb85dffff9e72e7608e43ffff7a6987f8e3a00000ebe98f8799ffffdb49e503ad20ffff7459da16aa6fffff28bbee24470000003f491ddc16000004b24de5cc8200000b946398ca1800002731dd7cf2dffffe61e8ad1cba4000001de517322b000001160c6a165c0000000000000000000ccd75d6afc3c0004c44792d2b7800006bf928c4aea000002269438a7120000ee1923c565e00002863cf942af000001130b960c030000071e4612030affffe6a68e99a343ffff72da416a2aeffffe5f23beff517ffff88ac3619ec200000651d05d5247ffffa5232d85b2000001c919c2eaf6ffffffffffffffffffff534377bfe0dffffffffffffffffffffad3378af2d18000042a1217f3b4000038546aee23c000011f5fc8a295200004ece8a2192b00000a85711a2db000009bd7f1afeb0c0004e93f702750d000069a4c07dcfa00005ec3d6c6c8650001afd107db37a3ffff99a478d731a0000a97d826bd99bffffc5728c0e4ef0000a24ba4cb0e3c0002bd85f8c6534ffff033ab871784bffff9e8160551d2ffffd89d8fc2d0ca0001f33d3cddea300004afe89fcff640000d72399c03a20000078cb51f567800002fe79711f180000c70ab3583f50000021926599a74000113decf066db80002667582c0d5a00001ef6569011b000000c7c05ef4600000224d2e2f058800003e41b87964a0000232b543c696000012bf5c61ef3a00000f90cd17295c000016e41a8fe5000001c0ebdd933680000000000000000000223effbe468ffffff8ff9a60cfb00000a70e317530c00015da025f7b7900006f9fb8027f4c00021fd624cf9dc000002ca71253388000381822e38a59ffffe27edb06662000007c69cdba63600002baab82eedd40000432030a0292fffffdcf9128703bffffe625519c678fffffed358d6ab6c00003e7c1e1ce3400000f0c66ac54640000000000000000000228eef4af09c00001d4c8bea638ffffffa6dc06851bffff528bd2075e2fffffc5ea2d6c59ffffffffffffffffffffeef06d4db4d800000000000000000001418848ac69c00003c49cead30200000bc562ad23b7ffffffffffffffffffff80fe1357567ffff9e1bf843dd6ffff4420c4754a87fffebbe63cb8528ffffb6b255dd592ffffeb49bfcaf9e2fffff9ca00a57623fffefa2a2bb99ddffffefade428859800016470e18ae9ffffffa0f26aec1880000815decb7bde000004b3417f3c9800010dce0058e4a00001b87a9c955880000250e66b0ed20000009c910c5207ffffc7f239f7809ffffffffffffffffffffebaf81abc18000003ebdb466f97fffff0e04ad3e24000000000000000000004e4ae25c6ebffffa60df51d8b77ffffe2d98fbb39400000032a764bcb7fffff5ade46972a00001b74eba5e0700000035cc042b0a0000d5005d60ff600001f1ea6e60b030000376ce19e03b00000fb2b2998439ffffea37227bac000001ee78fb150f8000095b235afa3b7fffe9583cdb474fffffff3991f06667fffff6319d8203afffff93bed5a36280000135e88ddf090000000000000000000000000000000000000000000000000003fd193fb071ffffcee28888aa57fffef265c98780fffffcef534fa093c0002acd5ac8a1960000272ef76a2dd40002435e5a8e79dfffff9fff861ceffffffac67073597bffff6f97d34df1f3fffdc5ab66fb10a000016c435c1e5ffffff8a5cfec2fa4ffffaaeccfd92f73ffff5a96cfaea96ffffe286803307e000000c71ad8ce74000004e55a86158400001562dae926c000000000000000000000000000000000000308a235772bffffffffffffffffffffffffffffffffffffffffffffffffffed2e13b97437ffffffffffffffffffffffffffffffffffe9cb9ba6407efffedccb917e0debfff7930dea06b0dffff0707a29bd9d3fffea340159cfc0fffea7c14e4663e7ffff905aa59b13fffff825d689c0ff8000004a44f32df3ffff7749b6f3b573ffff37bbc1ceca9ffffd9de4e2fa12800000000000000000000000000000000000000000000000000083c8db54287fffffffffffffffffffd63b9ed2103ffff731bcb9df0bbfffe1f2f53f438b7fffb0eee8b404f9fffea1c5b2c36d37fffd755a12ed145ffff2e064ae6f9b7ffff1387b118871fffff69b42d444a7ffffd6dd95cc1d37fff607a3616ba53fffcab1e631bea8ffffa70c90569bb7ffffaafb1bcb7cd0000001579410ffbffff141c2362346000008039542b37ffffe97b783c5d78fffff15cf1fd3a37fffb42214978ae5ffffffffffffffffffff81a1a1609b400000000000000000000019e667b6b9ffffebea9f1af67e00004f7d805e28200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,50975291089000468)

def pool48_5 : List Key := [(8,8,false), (8,9,false), (9,9,false)]
def amount48_5 : ℤ × ℕ := (0x407150bdea40000a032d52541300000882cfb50bc3fffffffffffffffffffee0e73caccf3fffffa10a9926eefffff99b5c340e5ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffef294907515f00001dc4ed7ebe3bffff6375f0c7f2f00001cc502b68417fffedc6aca4f1360000000000000000000000000000000000000000000000000000000000000000000542a6036977fffff67deecbf04000023f7f77f6acbffffdd3f5bc02f80000050b139d38300000b718dd45c87ffffe1648f12b5680000446f0e45ea4000000000000000000008799b580d0e800000fa8de98b2fffff8ebc8617bca000012ba82906e78000000000000000000000000000000000000ef7cf024ec00000099d9a7439bffff9fd55cdef49000009e876d4ec30000061ae19cff05fffffffffffffffffffffe5a93f370dffffffffffffffffffff453cf8f5f8bfffff4d0b0a4e2a400003a2057ca192000000000000000000004b501394ae7ffffc1e649a8c6a7fffffffffffffffffffab2e6c6702a80000000000000000000000000000000000072280cfe852fffff3b8aae71f6800006f3b3c64c29fffff5162d54fe0ffffffddc23706318000071251ea7dc0000000000000000000000000000000000000000000000000000000000000000000000000000000000062530a3658bfffffffffffffffffffee52c745fd7bffff96163a34357000000d87cdcdcf4000016755460543ffffe6528354af27ffffbdfb0775d8b0000000000000000000000000000000000000000000000000003ff2de9b55800002cabf27e154c00003b2dde0b06b00001b22acf48cd000003cb74df79330000000000000000000044f95bf08d80000073e98db3c27ffffffffffffffffffffffffffffffffffffe00af383a6000008fcd10045a000003390bacf2dd000000000000000000000e5ee9ebc740000000000000000000000000000000000005dc52366cffffffa8552faa542000005622685a06bffff79b0e2e923effffde6297a08e90000000000000000000014a849dbb75c000000000000000000015dc2d069d8c0000071e774fc440000000000000000000014c2820fbdd000000dfc62fa46fffffffffffffffffffffdec56c41c35fffffffffffffffffffff4764a5efc7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe2c945405b47ffff9599f45b91dffffffffffffffffffffffffffffffffffffddc17839913ffffffffffffffffffffdcedb311ec000000000000000000000000000000000000d760f7338f5fffffffffffffffffffffffffffffffffffd1cb6f8611fffffffffffffffffffffe38f8a0b274bffff99e552a62b400000000000000000000000000000000000000000000000000000000000000000015493d2387f3ffffffffffffffffffffd5436707650000000000000000000000de3c0dce7bfffffffffffffffffffffffffffffffffffff994a8106dfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff933059604effffffb1864f9682800009f61681cfe7ffff85877cff449fffff4bef3824f87ffffdf6ef600c59ffffec0207da6f23ffffe3ae9cceb26ffffffffffffffffffffbd6be40196ffffff77440ac3f87ffff1ed2798fa64fffff17294d02213fffec23bd0f9a47ffffff9b42f5dcd7ffff9431c4141420000000000000000000013df371eb81000000000000000000000b046063e1a0000033e34f5cf580000000000000000000000000000000000000000000000000000000000000000001cef4d8f30f000017062e13efbc0000dcabf0c1ac4000015c39c30b31400003a56fcbcb3200001763901c039400003e915eda72e000018024bf6ac180000bdf0be1659b00000625142566a000000000000000000000000000000000000000000000000000000000000000000000000000000000018fa879d24d4000129b0d40f32b000000000000000000008a68b0e986c00001cebe0a85d04000054158b680e900004d996e4d5f780000b3c5176aa2e00003c6e697c876000012aea22ee4b600000000000000000000a2f4ea01558fffff298ff59a27c0000d9343249bc1000000000000000000015416b18da63ffffffffffffffffffff560ba8eb0f2000000000000000000000000000000000003985d6cef16000000a2660d4495ffffe08bd1fc1313ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff38f5d2dca7bffff059661888acffffd6fdc735e183ffff372f4683157ffff8f1f8f7bffcfffffd436205d803ffffcc2d30edd407ffff65ab21b90a6ffffd92470564ec00000191f601139fffffe54123abed0fffffffffffffffffffffffffffffffffffeab3556c9ac3ffffb394b478fa5bfffe2226b52aa99fffffffffffffffffffffffffffffffffffb32c2a066347fffffffffffffffffffcce933e027cffffe4bf23114564000063bd81d0f070000012b0d45755dffffbe34a21551780001093f3e57195fffffffffffffffffffffffffffffffffffd223a035f0c7ffff2b0f8ba8a50fffffffffffffffffffffffffffffffffffec2c3e6cd31bfffe9787fb63c54fffffb944eb0da1c000000000000000000000000000000000005897b0dbf5500000000000000000000759c6b82d770000099f2dcdd1b4000000000000000000029af5ab0920fffffffffffffffffffff058a654b0a00000994d587896200000da82003a468000000000000000000000000000000000000000000000000000a0ebcec79bbffffffffffffffffffff531d4a0d4c800015959cda7c810000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003b1f541bf81000016eb3f53abf40000383034248da00003902e2e13f38000029ca00319b3000006e45f63f29c00003b72a4cb260000070a911b3f878000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000eb0ec6bd47c00004bcf3acc31bffffffffffffffffffffffffffffffffffff25f0d14287fffff546e3ff2845ffffe9997f657823fffe611305ebc87ffff9f51697ef2c7ffffff0f0bf769300000000000000000000000000000000000000000000000000042998667e6cfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff5ce6de510ec0000697bdf260c6000029c1965e5a100000694d2bf7df1000095870b1b992800000000000000000000c571f79bfb4000179b9f8f6b180000095caf039a98000037fb901fe45ffffe6b7ac12c6ffffffd9a805d2134000014d6995f8788000015e17ee7de8000000000000000000000000000000000000000000000000000000000000000000136987e3adee00000000000000000000000000000000000000000000000000078c01a331c800006b841a69fd1ffffffffffffffffffffca671d3e904000000000000000000000dc2ebf3e6cffffe7572bd0e1c40000042af1a24de00000000000000000000132c69a2009ffffe40dc0533057fffffc37bcc48aa00001e183de8c0680000684715ec39600001dcc1dec76a000000000000000000000000000000000000000000000000000000000000000000000a9f0f5f2e7fffffffffffffffffff89f4291e8a60000010abc689377ffff87e4a90956dffffec133f18a2e800000000000000000000000000000000000000000000000000000000000000000004cbfd28cc78000010abc689377ffffc275e6754acffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffd73a49848b6000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,9958874220922894)

def pool48 : List Key := (List.append pool48_0 (List.append pool48_1 (List.append pool48_2 (List.append pool48_3 (List.append pool48_4 pool48_5)))))

def total : ℤ × ℕ := packAdd ((packAdd value0 (packAdd value1 (packAdd value2 (packAdd value3 value4))))) ((packAdd (packAdd amount32_0 (packAdd amount32_1 (packAdd amount32_2 (packAdd amount32_3 amount32_4)))) (packAdd amount48_0 (packAdd amount48_1 (packAdd amount48_2 (packAdd amount48_3 (packAdd amount48_4 amount48_5)))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
lemma total_checked : packCheck 62 cr8.size total = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
lemma ninety_case : Solves atNinety := by
  have h₇ : Jumps 6 cr6 cr7 cj7 := fun i _ hs => jump_ok cchecked7 i hs
  have h₈ : Jumps 7 cr7 cr8 cj8 := fun i _ hs => jump_ok cchecked8 i hs
  have hi : ∀ i : Fin cr7.size, cr7[i] < 2^(tri 7) := by decide +kernel
  have hk32 : keyOK pc32 pg32 pz32 = true := by decide +kernel
  have hg32 : gramOK pg32 pz32 = true := by decide +kernel
  have hd32 : pd32.all (checkAct 32 pc32 pg32.size pz32) = true := by decide +kernel
  have he32 : (pool32.flatMap (orbitKeys pd32)).Perm (keyList pc32) := by decide +kernel
  have ho32 : pool32.all (orbitOK pd32) = true := by decide +kernel
  have hf32 : pool32.all (fits 32 pc32 pp32) = true := by decide +kernel
  have proof32_0 : flagPack 62 cj7 cj8 pc32 pp32 pg32 pd32 pool32_0 = amount32_0 := by decide +kernel
  have proof32_1 : flagPack 62 cj7 cj8 pc32 pp32 pg32 pd32 pool32_1 = amount32_1 := by decide +kernel
  have proof32_2 : flagPack 62 cj7 cj8 pc32 pp32 pg32 pd32 pool32_2 = amount32_2 := by decide +kernel
  have proof32_3 : flagPack 62 cj7 cj8 pc32 pp32 pg32 pd32 pool32_3 = amount32_3 := by decide +kernel
  have proof32_4 : flagPack 62 cj7 cj8 pc32 pp32 pg32 pd32 pool32_4 = amount32_4 := by decide +kernel
  have hk48 : keyOK pc48 pg48 pz48 = true := by decide +kernel
  have hg48 : gramOK pg48 pz48 = true := by decide +kernel
  have hd48 : pd48.all (checkAct 48 pc48 pg48.size pz48) = true := by decide +kernel
  have he48 : (pool48.flatMap (orbitKeys pd48)).Perm (keyList pc48) := by decide +kernel
  have ho48 : pool48.all (orbitOK pd48) = true := by decide +kernel
  have hf48 : pool48.all (fits 48 pc48 pp48) = true := by decide +kernel
  have proof48_0 : flagPack 62 cj7 cj8 pc48 pp48 pg48 pd48 pool48_0 = amount48_0 := by decide +kernel
  have proof48_1 : flagPack 62 cj7 cj8 pc48 pp48 pg48 pd48 pool48_1 = amount48_1 := by decide +kernel
  have proof48_2 : flagPack 62 cj7 cj8 pc48 pp48 pg48 pd48 pool48_2 = amount48_2 := by decide +kernel
  have proof48_3 : flagPack 62 cj7 cj8 pc48 pp48 pg48 pd48 pool48_3 = amount48_3 := by decide +kernel
  have proof48_4 : flagPack 62 cj7 cj8 pc48 pp48 pg48 pd48 pool48_4 = amount48_4 := by decide +kernel
  have proof48_5 : flagPack 62 cj7 cj8 pc48 pp48 pg48 pd48 pool48_5 = amount48_5 := by decide +kernel
  have verified0 : partialPack 62 cj7 cj8 group0 = value0 := by decide +kernel
  have verified1 : partialPack 62 cj7 cj8 group1 = value1 := by decide +kernel
  have verified2 : partialPack 62 cj7 cj8 group2 = value2 := by decide +kernel
  have verified3 : partialPack 62 cj7 cj8 group3 = value3 := by decide +kernel
  have verified4 : partialPack 62 cj7 cj8 group4 = value4 := by decide +kernel
  have h := (add_verified verified0 (add_verified verified1 (add_verified verified2 (add_verified verified3 verified4))))
  have a := simple_cert h₇ h₈ hi h
  have b32 := pair_cert (gate := atNinety) h₇ h₈ hi 32 hk32 hg32 hd32 he32 ho32 hf32 (combine_flags proof32_0 (combine_flags proof32_1 (combine_flags proof32_2 (combine_flags proof32_3 proof32_4))))
  have b48 := pair_cert (gate := atNinety) h₇ h₈ hi 48 hk48 hg48 hd48 he48 ho48 hf48 (combine_flags proof48_0 (combine_flags proof48_1 (combine_flags proof48_2 (combine_flags proof48_3 (combine_flags proof48_4 proof48_5)))))
  exact conclude ccover8 (a.add (b32.add b48)) total_checked

end AtNinety


lemma atNinety_cut : ∀ G : SimpleGraph (Fin 25), G.CliqueFree 3 → edges G = 180 → ∃ c, loss G c ≤ 50 :=
  eq90_cut AtNinety.ninety_case

end E23Certificate

theorem OMA.solution : OMA.R_Erdos23_erdos_23_variants_n5_R3_H2_R2_H2_R1_H1_R1_H2_R2_H2_R1.H1 := by
  classical
  intro G tf _ _ _ _ _ heq
  have bound : E23Certificate.edges G = 180 := by
    unfold E23Certificate.edges
    exact_mod_cast heq
  obtain ⟨c, hc⟩ := E23Certificate.atNinety_cut G tf bound
  unfold E23Certificate.loss at hc
  refine ⟨c, ?_⟩
  exact_mod_cast hc
