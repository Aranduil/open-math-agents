import OMAReductions.R_oeis_a237016_R1_H3_R1_H2_R1

/-!
# Rescaling square products of divisor sums

For each n from 310 through 1218, two families of splits suffice.
Their allowed prime supports overlap at just fifteen primes. Outside
these fifteen, every prime power multiplier works by scaling both
summands. Each exceptional prime genuinely obstructs this particular
method for some n. This says nothing negative about other splits of
the scaled integer.

The prime-power evaluation adapts the factor check for A036840.
-/

namespace SigmaPairs
open ArithmeticFunction

def Good (n a : ℕ) : Prop :=
  0 < a ∧ 2*a < n ∧ IsSquare (sigma 1 a * sigma 1 (n-a))

def Usable (t : ℕ) : Prop :=
  ∀ n : ℕ, 310 ≤ n → n ≤ 1218 → ∃ a, Good n a ∧ t.Coprime (a*(n-a))

private lemma mult {a b : ℕ} (h : a.Coprime b) :
    sigma 1 (a*b) = sigma 1 a * sigma 1 b :=
  (isMultiplicative_sigma (k := 1)).map_mul_of_coprime h

private structure Entry where
  arg : ℕ
  total : ℕ
  ok : Bool

private def unitEntry : Entry := ⟨1,1,true⟩

private def series (p : ℕ) : ℕ → ℕ :=
  Nat.rec 1 (fun i s => s + p^(i+1))

private def attach (p e : ℕ) (s : Entry) : Entry :=
  ⟨p^e*s.arg, series p e*s.total, s.ok && (p.gcd s.arg == 1)⟩

private def strip (p : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k+1, n => if n % p = 0 then strip p k (n/p) + 1 else 0

private def calcSum : ℕ → ℕ → Entry
  | 0, _ => unitEntry
  | k+1, n =>
    if n < 2 then unitEntry else
      let p := n.minFac
      let e := strip p 10 (n/p) + 1
      attach p e (calcSum k (n / p^e))

private lemma series_sum (p e : ℕ) :
    series p e = ∑ i ∈ Finset.range (e+1), p^i := by
  induction e with
  | zero => simp [series]
  | succ e ih =>
    change series p e + p^(e+1) = _
    rw [ih, Finset.sum_range_succ _ (e+1)]

private lemma attach_ok (p e : ℕ) (s : Entry) (hp : p.Prime)
    (ih : s.ok = true → sigma 1 s.arg = s.total) (ok : (attach p e s).ok = true) :
    sigma 1 (attach p e s).arg = (attach p e s).total := by
  simp only [attach, Bool.and_eq_true, beq_iff_eq] at ok
  have hc : Nat.Coprime (p^e) s.arg := Nat.Coprime.pow_left _ ok.2
  have hg : sigma 1 (p^e) = series p e := by
    simpa [series_sum] using (sigma_apply_prime_pow (k := 1) (i := e) hp)
  simp only [attach, mult hc, hg, ih ok.1]

private lemma sound (k n : ℕ) :
    (calcSum k n).ok = true → sigma 1 (calcSum k n).arg = (calcSum k n).total := by
  induction k generalizing n with
  | zero => simp [calcSum, unitEntry]
  | succ k ih =>
    rw [calcSum]
    split
    · simp [unitEntry]
    · exact attach_ok _ _ _ (Nat.minFac_prime (by omega)) (ih _)

private def valid (a : ℕ) : Bool :=
  (calcSum 5 a).ok && ((calcSum 5 a).arg == a)

private def total (a : ℕ) := (calcSum 5 a).total

private lemma exact_sum {a : ℕ} (h : valid a = true) : sigma 1 a = total a := by
  simp only [valid, Bool.and_eq_true, beq_iff_eq] at h
  have e := sound 5 a h.1
  rwa [h.2] at e

private def square (q : ℕ) : Bool := q == q.sqrt * q.sqrt

private lemma square_iff (q : ℕ) : square q = true ↔ IsSquare q := by
  rw [square, beq_iff_eq]
  constructor
  · exact fun h => ⟨q.sqrt,h⟩
  · rintro ⟨r,rfl⟩
    rw [Nat.sqrt_eq]

-- Two independent choices of small summand, nine bits per sum starting at 310.
private def leftCode : ℕ :=
  0x694c288bad2022382a034d8041621512840606008282c02038f8dcb223caac41c0ba106b112082c469f0780c0c010b0a80434199980a699388b02661e096ae462888c16030b80542060f878b602078387c21691cc2b1c1f3480a352a02ca459228280c5003954043e0a02c0555154200ccd1a9f00416110a8be515305d322a550889a163483c1c2158950060f008827005118582fb80781406cf008241e0e2c82c0a46410300c36018a8020d0581070631b0187059110090e0b412842c7303268a2170102504d407838c00f071185a5b1b00c0a0110814421606c01ab4c3f870c0851f944365b7eb6476b8141ac06690096cee061c0186c026c0092854421495e26e4058ba55ab8f3407c0493876441d8604059479b36a5101aec029c14980b23c4e0208c260b09818463d859dc1a13a280834100505218160b8ee033f8041821019fc02508c0200808060781a144f8b54cf6021a82a281c82c2273099380c1616028040b03881765d03281aa390100c4e0129c0c061c00b0ccd81238311fa03591c26a1770101b574da6eca280698ca234198dc264d1a04c48380d8d84a1430109426f4116c7c160f8789a984607c3c358f9302a473b9702215398f8061100828d24503be014371081c66333f8f26c2e118584235958e0aa03358041d1e35a64161e0f1a93005019f0020205854e4b807818aa1a5c008aa0a050500a070603c1c1a3ba3012a802052820523a11f3541180c4001019500252161111e2d1b9e02e34160593f592d0b8180e0582c428511818095e02808044e01878027f2090876392c9ec2a380587023180581840605d80938780380a982606930b26e668e5765914974184e04060dc234e04c090b13058be1a7b1744d1e1f020a0039b0043109268d4400b018d80213031ac12370139c10285d1f208200415018521a8e07c1a0da6c08174c050aa1f0f110820c0714434205405454040a015ac1f0d9302e60050a0a2072d8541e0c298444e621711836040283c1c0744071ac692688c62050f0cc42d922a105c3f06854ba3e28844b6550b0a84e2c0502c3c07058880c42380180415238087e030b805542229934142d0681c2c231b8842e3401a00020c1f0801e0e520ec9a043f80ca801028a48a0b0f8784627030308e2c011a02a4d0d01022131f82c0645008280c17038a80442540114a06070897a025f15034270401436cc0a1403e1e05ac83858078184451098084046088cc0a421b8345c0a198840e164403c1c4d2089818482307c3c05211f008230f878060b008708a11030b02a04010f814232380cf00106828540b039182ca50310844b8010a94c34198f0060b0085c506b0300cd4010103c1c210b9045a1b0f80cc00107804163f1c1542a061c8300a020902c58540f8100c6e01890021b1c8d82a66148f8221c018700278
private def rightCode : ℕ :=
  0x454c02cba1d022e80c0343804042151284060600828ee02038f8471c1085054820b9c86a5e1c82c449f078380c850b0a804341985c0a69e408b02061e03c1c022888c16030b80542050f878b602078382621691cc2b1c26b480a352a02c3a590f8280c5003954043e0a02c2b5520c600d931a9f00416540283c510385d322a5516474151783c1c113715006520088014051181c2f96142800608008241e0e2c82f6a521d0300d3c018a8020d0581070191b0194a5911008500b082842c73031508e1701024721b07818c00f070085a5b1b00c0a011181442bd06931aa2e11070c0d51f944365b39364a217140743e1e05a1c4e0f070186c820a809d654088155e2637058ba0a4886c0e57049384e4406860401d6a9b36a7a01870029c14980b23c4e020b6260b098184606858701a138bc0834198505218160b8ee03130041821018d40250c582008080f8741a14150b49ed50c13c2a281102c2273098980c1616028040b03881765d03280e80f0130c4e462f1a4061c00814ccab23830b2080411c64a1d50101aa54d916ca6a0698ca234198dc264d1a04c12382e8d45c2c360e942b3414947c160f878bc982387c3c35111302a2835170221539ac8061100828d22303884140f0701c66338d0f21c2e118144232840e0aa030f8041c0b3d130161e031a82a05011f0020205854e43708818681a03808aa0a050500e071a8595c1a178bc12ba1a050b01f0f2105d541180c400101854022e160451e2d1787c2e34050593e07238b8180e0582c421111818093f02808044e0181c023419adda40a2c8b80e380587022d805818403847009427803809541306930b26e668e42a5914974183a0406078604e028090b038b0be1a371744c301f020a003330043109268d440770c28416131b9b012060d1dc10020c0b82820040e818101a8e07c1a0d914081704050aa1f0f110740c070b02a2054054220473015b01f0d8282e39038a0a207470541e0c110444e625286c36040283c1c0744071fa692688c8c05070cc3ad922a305c3f06814ba3e511ec8a550b0a89a9b1a82c3c84058880c4f380180415238084c030b804ae22470a8142d0780c2c010c0842e3401898029b1f0801e0e0b8885e4b0400cc001028388a0b0b8784627030300a2c010382a080d01022131f82c0a45740280c17038a8041d5401072060708966021d15034130401436cc0a1403e1e05ac8209507818442f098084046089980a421b85c8c0a098740e164403c1c2f110981848231644e052116408170f878060b008708a0f030982604010f822232380cf00106828540b039182ca50310844b8010a85434198f006080085c44450300c50010103c1c440b85c5a1b0f80cd401078041c3f1c1542a6a1c8300a050905858540f810441d0189002381c8d82a661485c2218018700278

def leftSupport : ℕ := 8744495985051333490018699473810
def rightSupport : ℕ := 449915530278423405767630906581204470

private def small (code n : ℕ) := (code >>> (9*(n-310))) % 512

private def splitOK (M code n : ℕ) : Bool :=
  let a := small code n
  decide (0 < a ∧ 2*a < n ∧ a*(n-a) ∣ M^20) &&
    valid a && valid (n-a) && square (total a * total (n-a))

private def table (M code : ℕ) :=
  (List.range 909).all (fun i => splitOK M code (310+i))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
private theorem left_ok : table leftSupport leftCode = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
private theorem right_ok : table rightSupport rightCode = true := by decide +kernel

-- For each forbidden prime, one sum at which no coprime split works.
private def obstructions : List (ℕ × ℕ) :=
  [(2,311),(3,318),(5,341),(7,330),(11,331),(13,649),(17,315),(19,666),
   (23,477),(31,311),(41,330),(53,1017),(71,378),(89,666),(149,461)]

def common := (obstructions.map Prod.fst).prod

private def blocked (p n : ℕ) : Bool :=
  (List.range n).all fun a =>
    if 0 < a ∧ 2*a < n ∧ p.gcd (a*(n-a)) = 1 then
      valid a && valid (n-a) && !square (total a * total (n-a))
    else true

private def obstruction (v : ℕ × ℕ) :=
  decide (v.1.Prime ∧ 310 ≤ v.2 ∧ v.2 ≤ 1218) && blocked v.1 v.2

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
private theorem negatives :
    obstructions.all obstruction = true ∧ blocked 1 309 = true := by decide +kernel

private lemma read_table {t M code : ℕ} (tab : table M code = true)
    (co : t.Coprime M) : Usable t := by
  intro n lo hi
  have ok := List.all_eq_true.mp tab (n-310) (List.mem_range.mpr (by omega))
  change splitOK M code (310+(n-310)) = true at ok
  rw [Nat.add_sub_of_le lo] at ok
  simp only [splitOK, Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨hp,hs,hd⟩,ha⟩,hb⟩,hq⟩ := ok
  refine ⟨small code n, ⟨hp,hs,?_⟩, Nat.Coprime.of_dvd_right hd (co.pow_right 20)⟩
  rw [exact_sum ha, exact_sum hb]
  exact (square_iff _).mp hq

theorem either_support {t : ℕ} (co : t.Coprime leftSupport ∨ t.Coprime rightSupport) :
    Usable t := co.elim (read_table left_ok) (read_table right_ok)

private lemma impossible {p n a : ℕ} (h : blocked p n = true) (good : Good n a)
    (co : p.Coprime (a*(n-a))) : False := by
  obtain ⟨pos,lt,sq⟩ := good
  have e := List.all_eq_true.mp h a (List.mem_range.mpr (by omega))
  simp only [pos,lt,co.gcd_eq_one,and_self,if_true,Bool.and_eq_true] at e
  rw [exact_sum e.1.1, exact_sum e.1.2] at sq
  have hs := (square_iff _).mpr sq
  simp [hs] at e

theorem sharp : ¬ ∃ a, Good 309 a := by
  rintro ⟨a,ha⟩
  exact impossible negatives.2 ha (Nat.coprime_one_left _)

private lemma necessary_aux (l : List (ℕ × ℕ)) (all : l.all obstruction = true)
    {t : ℕ} (h : Usable t) : t.Coprime (l.map Prod.fst).prod := by
  induction l with
  | nil => exact Nat.coprime_one_right t
  | cons v l ih =>
    obtain ⟨p,n⟩ := v
    simp only [List.all_cons, obstruction, Bool.and_eq_true, decide_eq_true_eq] at all
    obtain ⟨⟨⟨hp,lo,hi⟩,bad⟩,tail⟩ := all
    refine Nat.Coprime.mul_right ?_ (ih tail)
    apply Nat.Coprime.symm
    apply hp.coprime_iff_not_dvd.mpr
    intro dvd
    obtain ⟨a,good,hco⟩ := h n lo hi
    exact impossible bad good (Nat.Coprime.of_dvd_left dvd hco)

theorem necessary {t : ℕ} (h : Usable t) : t.Coprime common :=
  necessary_aux _ negatives.1 h

theorem prime_criterion {p : ℕ} (hp : p.Prime) : Usable p ↔ ¬ p ∣ common := by
  refine ⟨fun h => hp.coprime_iff_not_dvd.mp (necessary h),fun h => either_support ?_⟩
  rw [hp.coprime_iff_not_dvd, hp.coprime_iff_not_dvd]
  by_cases d : p ∣ leftSupport
  · right
    intro e
    apply h
    rw [show common = leftSupport.gcd rightSupport by decide +kernel]
    exact Nat.dvd_gcd d e
  · exact Or.inl d

theorem scale {t a n : ℕ} (ht : 0 < t) (hg : Good n a)
    (co : t.Coprime (a*(n-a))) : Good (t*n) (t*a) := by
  obtain ⟨h₁,h₂,⟨r,hr⟩⟩ := hg
  obtain ⟨ha,hb⟩ := Nat.coprime_mul_iff_right.mp co
  refine ⟨Nat.mul_pos ht h₁, ?_, ?_⟩
  · rw [mul_left_comm]
    exact Nat.mul_lt_mul_of_pos_left h₂ ht
  · refine ⟨sigma 1 t * r, ?_⟩
    rw [← Nat.mul_sub, mult ha, mult hb, mul_mul_mul_comm, hr]
    ring

theorem scaled {t n : ℕ} (ht : 0 < t) (h : Usable t) (lo : 310 ≤ n) (hi : n ≤ 1218) :
    ∃ a, Good (t*n) a := by
  obtain ⟨a,g,c⟩ := h n lo hi
  exact ⟨t*a, scale ht g c⟩

theorem prime_power {p n : ℕ} (hp : p.Prime) (ok : ¬ p ∣ common) (e : ℕ)
    (lo : 310 ≤ n) (hi : n ≤ 1218) : ∃ a, Good (p^e*n) a := by
  obtain ⟨a,g,c⟩ := (prime_criterion hp).mpr ok n lo hi
  exact ⟨p^e*a, scale (Nat.pow_pos hp.pos) g (c.pow_left e)⟩

end SigmaPairs

theorem OMA.solution : OMA.R_oeis_a237016_R1_H3_R1_H2_R1.H1 := by
  intro n lo hi
  have h := SigmaPairs.either_support (t := 1) (Or.inl (Nat.coprime_one_left _))
  obtain ⟨a,hg,_⟩ := h n (by omega) hi
  exact ⟨a,hg⟩
