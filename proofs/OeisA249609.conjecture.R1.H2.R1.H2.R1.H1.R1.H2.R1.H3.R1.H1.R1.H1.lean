import OMAReductions.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1

/-!
# Ten progressions with an even binary digit sum in a Pascal row

We use PanPapag's periodic_column. The binary XOR lemma follows the
earlier column proofs in this chain. For large exponents we stream
the division, XORing each quotient block into a single accumulator.
Only a single block width is needed, even for the exponent 99973985.
The final fold checks parity, and the congruences extend each witness
to infinitely many parameters beyond the bound of 300.
-/

namespace OMA.PascalProgressions

open OMA.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1

private theorem weight_half (n : ℕ) :
    (Nat.digits 2 n).count 1 = (Nat.digits 2 (n/2)).count 1 + n%2 := by
  have hh := count_ones_append (n/2) 1 (n%2) (by simpa using Nat.mod_lt n (by decide : 0 < 2))
  rw [pow_one, Nat.div_add_mod'] at hh
  change (Nat.digits 2 n).count 1 = (Nat.digits 2 (n / 2)).count 1 + (Nat.digits 2 (n % 2)).count 1 at hh
  rw [hh]
  have h : n%2 = 0 ∨ n%2 = 1 := by omega
  rcases h with h | h <;> rw [h] <;> rfl

private theorem xor_weight (a b : ℕ) : (Nat.digits 2 (a ^^^ b)).count 1 % 2 = ((Nat.digits 2 a).count 1 + (Nat.digits 2 b).count 1) % 2 := by
  induction h : a+b using Nat.strong_induction_on generalizing a b with
  | h n ih =>
    by_cases hzero : n = 0
    · have ha : a = 0 := by omega
      have hb : b = 0 := by omega
      subst a; subst b; rfl
    have half := ih (a/2+b/2) (by omega) (a/2) (b/2) rfl
    have ha := weight_half a
    have hb := weight_half b
    have hab := weight_half (a ^^^ b)
    rw [Nat.xor_div_two] at hab
    have hmod := Nat.xor_mod_two_eq (m := a) (n := b)
    omega

private def run (w t d : ℕ) (ds : List (Bool × ℕ)) : ℕ × ℕ :=
  ds.foldr (fun s p =>
    let v := (((p.1 <<< w) + (if s.1 then (1 <<< w) - 1 else 0)) <<< t) + s.2
    (v % d, p.2 ^^^ (v / d))) (0, 0)

private def shrink : ℕ → ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ) (fun n => n)
    (fun j f v => let high := v >>> (2^j)
                  f (high ^^^ (v - (high <<< (2^j)))))

private theorem shrink_parity (j n : ℕ) :
    (Nat.digits 2 (shrink j n)).count 1 % 2 = (Nat.digits 2 n).count 1 % 2 := by
  induction j generalizing n with
  | zero => rfl
  | succ j ih =>
    let w := 2^j
    have splitLow : n - ((n >>> w) <<< w) = n % 2^w := by
      rw [Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq, Nat.mul_comm]
      have h := Nat.mod_add_div n (2^w)
      omega
    change (Nat.digits 2 (shrink j ((n >>> w) ^^^ (n - ((n >>> w) <<< w))))).count 1 % 2 = _
    rw [splitLow, Nat.shiftRight_eq_div_pow, ih, xor_weight]
    have h := count_ones_append (n/2^w) w (n%2^w) (Nat.mod_lt _ (by positivity))
    rw [Nat.div_add_mod'] at h
    exact congrArg (· % 2) h.symm

private def word (w t : ℕ) (ds : List (Bool × ℕ)) : ℕ :=
  ds.foldr (fun s v => (v * 2^w + (if s.1 then 2^w-1 else 0)) * 2^t + s.2) 0

/-- The partial quotient has the same binary weight modulo two as the
XOR of the quotient blocks. The partial remainder is exact. -/
private lemma append_block (d x y e c : ℕ) (hd : 0 < d) (hc : c < 2^e)
    (hy : (Nat.digits 2 y).count 1 % 2 = (Nat.digits 2 (x/d)).count 1 % 2) :
    let v := x%d * 2^e + c
    v%d = (x * 2^e + c)%d ∧
    (Nat.digits 2 (y ^^^ (v/d))).count 1 % 2 =
      (Nat.digits 2 ((x * 2^e + c)/d)).count 1 % 2 := by
  have he : x * 2^e + c = (x%d * 2^e + c) + (x/d * 2^e)*d := by
    calc
      x*2^e + c = (x%d+d*(x/d))*2^e+c := by rw [Nat.mod_add_div]
      _ = _ := by ring
  have hv : (x%d * 2^e + c)/d < 2^e := by
    apply (Nat.div_lt_iff_lt_mul hd).mpr
    have h := Nat.mul_le_mul_right (2^e) (Nat.succ_le_of_lt (Nat.mod_lt x hd))
    rw [Nat.succ_mul] at h
    nlinarith only [h, hc]
  dsimp only
  rw [he, Nat.add_mul_mod_self_right, Nat.add_mul_div_right _ _ hd,
      Nat.add_comm ((x%d * 2^e + c)/d), count_ones_append _ _ _ hv, xor_weight]
  exact ⟨rfl, by omega⟩

private theorem run_correct (w t d : ℕ) (ds : List (Bool × ℕ)) (hd : 0 < d)
    (hc : ∀ s ∈ ds, s.2 < 2^t) :
    (run w t d ds).1 = word w t ds % d ∧
    (Nat.digits 2 (run w t d ds).2).count 1 % 2 =
      (Nat.digits 2 (word w t ds / d)).count 1 % 2 := by
  induction ds with
  | nil => simp [run, word]
  | cons s ds ih =>
    obtain ⟨hr,hq⟩ := ih (fun a ha => hc a (by simp [ha]))
    have hs := hc s (by simp)
    let m := if s.1 then 2^w-1 else 0
    have hm : m < 2^w := by
      have hp := Nat.two_pow_pos w
      dsimp [m]
      split <;> omega
    have hv : m * 2^t + s.2 < 2^(w+t) := by
      have h := Nat.mul_le_mul_right (2^t) (Nat.succ_le_of_lt hm)
      rw [Nat.succ_mul] at h
      rw [pow_add]
      omega
    have step := append_block d (word w t ds) (run w t d ds).2 (w+t) _ hd hv hq
    have hx (a : ℕ) : a * 2^(w+t) + (m * 2^t + s.2) =
        (a * 2^w + m) * 2^t + s.2 := by rw [pow_add]; ring
    rw [hx, hx] at step
    simp only [run, List.foldr_cons, Nat.shiftLeft_eq, Nat.one_mul, word] at hr step ⊢
    rw [hr]
    exact step

private lemma raise_mod {d n m r s : ℕ} (b : ℕ)
    (h : 2^n ≡ r [MOD d]) (hm : n*b = m) (hs : r^b % d = s) :
    2^m ≡ s [MOD d] := by
  subst m s
  rw [pow_mul]
  exact (h.pow b).trans (Nat.mod_modEq _ _).symm

private theorem lift {a k d z l w : ℕ} {ds : List (Bool × ℕ)}
    (ha : 96 ≤ a) (hk : 1 ≤ k) (hu : k ≤ 32) (hd : 0 < d)
    (hm : 2^l % d = 1 % d) (hf : k.factorial = d * 2^z)
    (hc : ∀ s ∈ ds, s.2 < 2^96)
    (hw : ∀ u, word u 96 ds = (2^(u+96)).descFactorial k)
    (he : (a-96) % (l+l) = w)
    (check : shrink 27 (run w 96 d ds).2 = 0) :
    ∃ j ∈ List.range' 1 (2 ^ a), OeisA249609.isEvil ((2^a).choose j) = true := by
  have hb : 32 ≤ 2^a := Nat.pow_le_pow_right (by decide : 0 < 2) (show 5 ≤ a by omega)
  apply witness a k hk (hu.trans hb)
  apply (periodic_column (ds := ds) ha hd hm hc hw hf).2
  rw [he, ← hw, ← (run_correct w 96 d ds hd hc).2, ← shrink_parity 27, check]
  rfl

/-- Coefficients in increasing order, with one trailing zero.
Adding a disjoint pair of vertex weights X and 1, with edge weight j,
multiplies the signed matching polynomial by X-j. -/
private def addPair (j : ℤ) : ℤ → List ℤ → List ℤ
  | c, [] => [c]
  | c, a :: as => (c - j*a) :: addPair j a as

private def coeff : ℕ → List ℤ
  | 0 => [1, 0]
  | n+1 => addPair n 0 (coeff n)

private def value (X : ℤ) : List ℤ → ℤ
  | [] => 0
  | a :: as => value X as * X + a

private lemma value_pair (X j c : ℤ) (as : List ℤ) :
    value X (addPair j c as) = (X-j) * value X as + c := by
  induction as generalizing c with
  | nil => simp [addPair, value]
  | cons a as ih =>
    rw [addPair, value, ih, value]
    ring

private lemma value_coeff (X n : ℕ) (hn : n ≤ X) :
    value X (coeff n) = (X.descFactorial n : ℤ) := by
  induction n with
  | zero => simp [coeff, value]
  | succ n ih =>
    rw [coeff, value_pair, ih (by omega), Nat.descFactorial_succ,
      Nat.cast_mul, Nat.cast_sub (by omega), add_zero]

/-- Recover the signed coefficients, carrying the borrow up one place. -/
private def unborrow (B : ℕ) : ℤ → List (Bool × ℕ) → List ℤ
  | c, [] => [c]
  | c, (b,s) :: ds =>
    (s + c - if b then (B:ℤ) else 0) :: unborrow B (if b then 1 else 0) ds

private def pack (x B : ℕ) (ds : List (Bool × ℕ)) : ℕ :=
  ds.foldr (fun s v => (v * x + (if s.1 then x-1 else 0)) * B + s.2) 0

set_option maxHeartbeats 800000 in
private lemma value_unborrow (x B : ℕ) (hx : 1 ≤ x) (c : ℤ) (ds : List (Bool × ℕ)) :
    value (↑(x*B)) (unborrow B c ds) = (pack x B ds : ℤ) + c := by
  induction ds generalizing c with
  | nil =>
    change 0 * (↑(x*B) : ℤ) + c = ((0 : ℕ) : ℤ) + c
    rw [zero_mul, Nat.cast_zero]
  | cons s ds ih =>
    obtain ⟨b,s⟩ := s
    rw [unborrow, value, ih]
    have hword : pack x B ((b,s) :: ds) =
        (pack x B ds * x + (if b then x-1 else 0)) * B + s := rfl
    rw [hword]
    cases b <;> simp [Nat.cast_sub hx] <;> ring

private lemma from_matching (k : ℕ) (ds : List (Bool × ℕ)) (hk : k ≤ 32)
    (hc : unborrow (2^96) 0 ds = coeff k) (u : ℕ) :
    word u 96 ds = (2^(u+96)).descFactorial k := by
  have h := value_unborrow (2^u) (2^96) Nat.one_le_two_pow 0 ds
  have hX : 32 ≤ 2^(u+96) :=
    Nat.pow_le_pow_right (by decide : 0 < 2) (show 5 ≤ u+96 by omega)
  rw [hc, ← pow_add 2 u 96, value_coeff _ _ (hk.trans hX), add_zero] at h
  exact Int.ofNat_inj.mp h.symm


private theorem period21 : (2:ℕ)^321489000 % 194896477400625 = 1 % 194896477400625 := by
  have h0 : (2:ℕ)^81 ≡ 120805700435477 [MOD 194896477400625] := by decide
  have h1 : (2:ℕ)^6561 ≡ 101558629817702 [MOD 194896477400625] :=
    raise_mod (n := 81) (m := 6561) (r := 120805700435477) (s := 101558629817702)
      81 h0 (by decide) (by decide +kernel)
  have h2 : (2:ℕ)^820125 ≡ 15045778713932 [MOD 194896477400625] :=
    raise_mod (n := 6561) (m := 820125) (r := 101558629817702) (s := 15045778713932)
      125 h1 (by decide) (by decide +kernel)
  have h3 : (2:ℕ)^40186125 ≡ 110505277848932 [MOD 194896477400625] :=
    raise_mod (n := 820125) (m := 40186125) (r := 15045778713932) (s := 110505277848932)
      49 h2 (by decide) (by decide +kernel)
  have h4 : (2:ℕ)^321489000 ≡ 1 [MOD 194896477400625] :=
    raise_mod (n := 40186125) (m := 321489000) (r := 110505277848932) (s := 1)
      8 h3 (by decide) (by decide +kernel)
  exact h4

private def ds21 : List (Bool × ℕ) := [
    (false, 0),
    (false, 2432902008176640000),
    (true, 79228162505511389556782350336),
    (false, 13803759753640703999),
    (true, 79228162501393406348392961536),
    (false, 8037811822645051775),
    (true, 79228162510664358075596343136),
    (false, 1206647803780373359),
    (true, 79228162513953003950382559696),
    (false, 63030812099294895),
    (true, 79228162514254195293678438886),
    (false, 1307535010540394),
    (true, 79228162514264202008361050806),
    (false, 11310276995380),
    (true, 79228162514264336837432765836),
    (false, 40171771629),
    (true, 79228162514264337591871669516),
    (false, 53327945),
    (true, 79228162514264337593542693486),
    (false, 20614),
    (true, 79228162514264337593543950126),
    (false, 0)]

private theorem digits21 : ∀ s ∈ ds21, s.2 < 2^96 := by
  unfold ds21
  decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem factorial21 (u : ℕ) :
    word u 96 ds21 = (2^(u+96)).descFactorial 21 :=
  from_matching 21 ds21 (by decide) (by decide +kernel) u

private theorem period22 : (2:ℕ)^3536379000 % 2143861251406875 = 1 % 2143861251406875 := by
  have h0 : (2:ℕ)^81 ≡ 1874873997041102 [MOD 2143861251406875] := by decide
  have h1 : (2:ℕ)^6561 ≡ 1076041016820827 [MOD 2143861251406875] :=
    raise_mod (n := 81) (m := 6561) (r := 1874873997041102) (s := 1076041016820827)
      81 h0 (by decide) (by decide +kernel)
  have h2 : (2:ℕ)^820125 ≡ 1379321120518307 [MOD 2143861251406875] :=
    raise_mod (n := 6561) (m := 820125) (r := 1076041016820827) (s := 1379321120518307)
      125 h1 (by decide) (by decide +kernel)
  have h3 : (2:ℕ)^40186125 ≡ 305401755249557 [MOD 2143861251406875] :=
    raise_mod (n := 820125) (m := 40186125) (r := 1379321120518307) (s := 305401755249557)
      49 h2 (by decide) (by decide +kernel)
  have h4 : (2:ℕ)^321489000 ≡ 194896477400626 [MOD 2143861251406875] :=
    raise_mod (n := 40186125) (m := 321489000) (r := 305401755249557) (s := 194896477400626)
      8 h3 (by decide) (by decide +kernel)
  have h5 : (2:ℕ)^3536379000 ≡ 1 [MOD 2143861251406875] :=
    raise_mod (n := 321489000) (m := 3536379000) (r := 194896477400626) (s := 1)
      11 h4 (by decide) (by decide +kernel)
  exact h5

private def ds22 : List (Bool × ℕ) := [
    (false, 0),
    (true, 79228162463173395421834510336),
    (false, 186244810780170239999),
    (true, 79228162215632434730327566336),
    (false, 284093315901811468799),
    (true, 79228162332599358072846874240),
    (false, 83637381699544802975),
    (true, 79228162485324754196208502576),
    (false, 7744654310169576799),
    (true, 79228162512629356896297366880),
    (false, 276019109275035345),
    (true, 79228162514226737058457090591),
    (false, 4154823851430524),
    (true, 79228162514263964492544147805),
    (false, 27188611869880),
    (true, 79228162514264335993825561606),
    (false, 75289668849),
    (true, 79228162514264337590751782650),
    (false, 79721795),
    (true, 79228162514264337593542260571),
    (false, 25024),
    (true, 79228162514264337593543950105),
    (false, 0)]

private theorem digits22 : ∀ s ∈ ds22, s.2 < 2^96 := by
  unfold ds22
  decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem factorial22 (u : ℕ) :
    word u 96 ds22 = (2^(u+96)).descFactorial 22 :=
  from_matching 22 ds22 (by decide) (by decide +kernel) u

private theorem period24 : (2:ℕ)^10609137000 % 147926426347074375 = 1 % 147926426347074375 := by
  have h0 : (2:ℕ)^81 ≡ 117643381573012352 [MOD 147926426347074375] := by decide
  have h1 : (2:ℕ)^6561 ≡ 110412964838571452 [MOD 147926426347074375] :=
    raise_mod (n := 81) (m := 6561) (r := 117643381573012352) (s := 110412964838571452)
      81 h0 (by decide) (by decide +kernel)
  have h2 : (2:ℕ)^820125 ≡ 54975852405690182 [MOD 147926426347074375] :=
    raise_mod (n := 6561) (m := 820125) (r := 110412964838571452) (s := 54975852405690182)
      125 h1 (by decide) (by decide +kernel)
  have h3 : (2:ℕ)^40186125 ≡ 137512521845289557 [MOD 147926426347074375] :=
    raise_mod (n := 820125) (m := 40186125) (r := 54975852405690182) (s := 137512521845289557)
      49 h2 (by decide) (by decide +kernel)
  have h4 : (2:ℕ)^321489000 ≡ 139545877818847501 [MOD 147926426347074375] :=
    raise_mod (n := 40186125) (m := 321489000) (r := 137512521845289557) (s := 139545877818847501)
      8 h3 (by decide) (by decide +kernel)
  have h5 : (2:ℕ)^10609137000 ≡ 1 [MOD 147926426347074375] :=
    raise_mod (n := 321489000) (m := 10609137000) (r := 139545877818847501) (s := 1)
      33 h4 (by decide) (by decide +kernel)
  exact h5

private def ds24 : List (Bool × ℕ) := [
    (false, 0),
    (true, 79228136662247598708567310336),
    (false, 96538966652493066239999),
    (true, 79228002974414061526683406336),
    (false, 157375898285941510732799),
    (true, 79228057508953581676090965760),
    (false, 50779532534302850198975),
    (true, 79228143925487982541594173760),
    (false, 5304713715525445812975),
    (true, 79228161309515077431806317840),
    (false, 220984454979433717395),
    (true, 79228162481182626224969745340),
    (false, 4070384057007569520),
    (true, 79228162513850980879242636280),
    (false, 34701806448704205),
    (true, 79228162514261931547505305780),
    (false, 137272511800830),
    (true, 79228162514264331192953614240),
    (false, 241276443495),
    (true, 79228162514264337586309280740),
    (false, 168423870),
    (true, 79228162514264337593541017560),
    (false, 35925),
    (true, 79228162514264337593543950060),
    (false, 0)]

private theorem digits24 : ∀ s ∈ ds24, s.2 < 2^96 := by
  unfold ds24
  decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem factorial24 (u : ℕ) :
    word u 96 ds24 = (2^(u+96)).descFactorial 24 :=
  from_matching 24 ds24 (by decide) (by decide +kernel) u

private theorem period26 : (2:ℕ)^3447969525000 % 48076088562799171875 = 1 % 48076088562799171875 := by
  have h0 : (2:ℕ)^81 ≡ 8993228962397474852 [MOD 48076088562799171875] := by decide
  have h1 : (2:ℕ)^6561 ≡ 19488774816305314577 [MOD 48076088562799171875] :=
    raise_mod (n := 81) (m := 6561) (r := 8993228962397474852) (s := 19488774816305314577)
      81 h0 (by decide) (by decide +kernel)
  have h2 : (2:ℕ)^820125 ≡ 42509860214016035807 [MOD 48076088562799171875] :=
    raise_mod (n := 6561) (m := 820125) (r := 19488774816305314577) (s := 42509860214016035807)
      125 h1 (by decide) (by decide +kernel)
  have h3 : (2:ℕ)^40186125 ≡ 34012664155325321432 [MOD 48076088562799171875] :=
    raise_mod (n := 820125) (m := 40186125) (r := 42509860214016035807) (s := 34012664155325321432)
      49 h2 (by decide) (by decide +kernel)
  have h4 : (2:ℕ)^321489000 ≡ 32239580395133986876 [MOD 48076088562799171875] :=
    raise_mod (n := 40186125) (m := 321489000) (r := 34012664155325321432) (s := 32239580395133986876)
      8 h3 (by decide) (by decide +kernel)
  have h5 : (2:ℕ)^10609137000 ≡ 4141939937718082501 [MOD 48076088562799171875] :=
    raise_mod (n := 321489000) (m := 10609137000) (r := 32239580395133986876) (s := 4141939937718082501)
      33 h4 (by decide) (by decide +kernel)
  have h6 : (2:ℕ)^265228425000 ≡ 7396321317353718751 [MOD 48076088562799171875] :=
    raise_mod (n := 10609137000) (m := 265228425000) (r := 4141939937718082501) (s := 7396321317353718751)
      25 h5 (by decide) (by decide +kernel)
  have h7 : (2:ℕ)^3447969525000 ≡ 1 [MOD 48076088562799171875] :=
    raise_mod (n := 265228425000) (m := 3447969525000) (r := 7396321317353718751) (s := 1)
      13 h6 (by decide) (by decide +kernel)
  exact h7

private def ds26 : List (Bool × ℕ) := [
    (false, 0),
    (true, 79212651304221006607559950336),
    (false, 59190128811701203599359999),
    (true, 79127682342715986431995150336),
    (false, 102339530601744675672575999),
    (true, 79157288368944499920866753536),
    (false, 35770355645907606826362623),
    (true, 79214416046046369666565270336),
    (false, 4144457803247115877036799),
    (true, 79227161144959824752169840336),
    (false, 196928100451110820242879),
    (true, 79228130632249962295031167836),
    (false, 4284218746244111474799),
    (true, 79228162033719778850810405211),
    (false, 45145946926994481864),
    (true, 79228162510706964740069396586),
    (false, 234961569422786049),
    (true, 79228162514251364840225407461),
    (false, 595667304367134),
    (true, 79228162514264315029606125336),
    (false, 696829576299),
    (true, 79228162514264337576296845461),
    (false, 333685494),
    (true, 79228162514264337593539091586),
    (false, 50049),
    (true, 79228162514264337593543950011),
    (false, 0)]

private theorem digits26 : ∀ s ∈ ds26, s.2 < 2^96 := by
  unfold ds26
  decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem factorial26 (u : ℕ) :
    word u 96 ds26 = (2^(u+96)).descFactorial 26 :=
  from_matching 26 ds26 (by decide) (by decide +kernel) u

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem check23 : shrink 27 (run 8119889 96 194896477400625 ds21).2 = 0 := by
  decide +kernel

theorem progression23 (t : ℕ) (ht : t % 1890 = 23) :
    ∃ k ∈ List.range' 1 (2 ^ (340200*t+295385)),
      OeisA249609.isEvil ((2 ^ (340200*t+295385)).choose k) = true := by
  exact lift (k := 21) (z := 18) (l := 321489000) (d := 194896477400625) (ds := ds21)
    (a := 340200*t+295385) (w := 8119889) (by omega) (by decide) (by decide) (by decide)
    period21 (by decide) digits21 factorial21 (by omega) check23

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem check41 : shrink 27 (run 14243489 96 2143861251406875 ds22).2 = 0 := by
  decide +kernel

theorem progression41 (t : ℕ) (ht : t % 20790 = 41) :
    ∃ k ∈ List.range' 1 (2 ^ (340200*t+295385)),
      OeisA249609.isEvil ((2 ^ (340200*t+295385)).choose k) = true := by
  exact lift (k := 22) (z := 19) (l := 3536379000) (d := 2143861251406875) (ds := ds22)
    (a := 340200*t+295385) (w := 14243489) (by omega) (by decide) (by decide) (by decide)
    period22 (by decide) digits22 factorial22 (by omega) check41

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem check77 : shrink 27 (run 26490689 96 48076088562799171875 ds26).2 = 0 := by
  decide +kernel

theorem progression77 (t : ℕ) (ht : t % 20270250 = 77) :
    ∃ k ∈ List.range' 1 (2 ^ (340200*t+295385)),
      OeisA249609.isEvil ((2 ^ (340200*t+295385)).choose k) = true := by
  exact lift (k := 26) (z := 23) (l := 3447969525000) (d := 48076088562799171875) (ds := ds26)
    (a := 340200*t+295385) (w := 26490689) (by omega) (by decide) (by decide) (by decide)
    period26 (by decide) digits26 factorial26 (by omega) check77

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem check113 : shrink 27 (run 38737889 96 2143861251406875 ds22).2 = 0 := by
  decide +kernel

theorem progression113 (t : ℕ) (ht : t % 20790 = 113) :
    ∃ k ∈ List.range' 1 (2 ^ (340200*t+295385)),
      OeisA249609.isEvil ((2 ^ (340200*t+295385)).choose k) = true := by
  exact lift (k := 22) (z := 19) (l := 3536379000) (d := 2143861251406875) (ds := ds22)
    (a := 340200*t+295385) (w := 38737889) (by omega) (by decide) (by decide) (by decide)
    period22 (by decide) digits22 factorial22 (by omega) check113

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem check131 : shrink 27 (run 44861489 96 2143861251406875 ds22).2 = 0 := by
  decide +kernel

theorem progression131 (t : ℕ) (ht : t % 20790 = 131) :
    ∃ k ∈ List.range' 1 (2 ^ (340200*t+295385)),
      OeisA249609.isEvil ((2 ^ (340200*t+295385)).choose k) = true := by
  exact lift (k := 22) (z := 19) (l := 3536379000) (d := 2143861251406875) (ds := ds22)
    (a := 340200*t+295385) (w := 44861489) (by omega) (by decide) (by decide) (by decide)
    period22 (by decide) digits22 factorial22 (by omega) check131

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem check167 : shrink 27 (run 57108689 96 147926426347074375 ds24).2 = 0 := by
  decide +kernel

theorem progression167 (t : ℕ) (ht : t % 62370 = 167) :
    ∃ k ∈ List.range' 1 (2 ^ (340200*t+295385)),
      OeisA249609.isEvil ((2 ^ (340200*t+295385)).choose k) = true := by
  exact lift (k := 24) (z := 22) (l := 10609137000) (d := 147926426347074375) (ds := ds24)
    (a := 340200*t+295385) (w := 57108689) (by omega) (by decide) (by decide) (by decide)
    period24 (by decide) digits24 factorial24 (by omega) check167

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem check203 : shrink 27 (run 69355889 96 194896477400625 ds21).2 = 0 := by
  decide +kernel

theorem progression203 (t : ℕ) (ht : t % 1890 = 203) :
    ∃ k ∈ List.range' 1 (2 ^ (340200*t+295385)),
      OeisA249609.isEvil ((2 ^ (340200*t+295385)).choose k) = true := by
  exact lift (k := 21) (z := 18) (l := 321489000) (d := 194896477400625) (ds := ds21)
    (a := 340200*t+295385) (w := 69355889) (by omega) (by decide) (by decide) (by decide)
    period21 (by decide) digits21 factorial21 (by omega) check203

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem check221 : shrink 27 (run 75479489 96 2143861251406875 ds22).2 = 0 := by
  decide +kernel

theorem progression221 (t : ℕ) (ht : t % 20790 = 221) :
    ∃ k ∈ List.range' 1 (2 ^ (340200*t+295385)),
      OeisA249609.isEvil ((2 ^ (340200*t+295385)).choose k) = true := by
  exact lift (k := 22) (z := 19) (l := 3536379000) (d := 2143861251406875) (ds := ds22)
    (a := 340200*t+295385) (w := 75479489) (by omega) (by decide) (by decide) (by decide)
    period22 (by decide) digits22 factorial22 (by omega) check221

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem check257 : shrink 27 (run 87726689 96 2143861251406875 ds22).2 = 0 := by
  decide +kernel

theorem progression257 (t : ℕ) (ht : t % 20790 = 257) :
    ∃ k ∈ List.range' 1 (2 ^ (340200*t+295385)),
      OeisA249609.isEvil ((2 ^ (340200*t+295385)).choose k) = true := by
  exact lift (k := 22) (z := 19) (l := 3536379000) (d := 2143861251406875) (ds := ds22)
    (a := 340200*t+295385) (w := 87726689) (by omega) (by decide) (by decide) (by decide)
    period22 (by decide) digits22 factorial22 (by omega) check257

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem check293 : shrink 27 (run 99973889 96 2143861251406875 ds22).2 = 0 := by
  decide +kernel

theorem progression293 (t : ℕ) (ht : t % 20790 = 293) :
    ∃ k ∈ List.range' 1 (2 ^ (340200*t+295385)),
      OeisA249609.isEvil ((2 ^ (340200*t+295385)).choose k) = true := by
  exact lift (k := 22) (z := 19) (l := 3536379000) (d := 2143861251406875) (ds := ds22)
    (a := 340200*t+295385) (w := 99973889) (by omega) (by decide) (by decide) (by decide)
    period22 (by decide) digits22 factorial22 (by omega) check293

end OMA.PascalProgressions

open OMA.PascalProgressions in
theorem OMA.solution : OMA.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1.H1 := by
  intro t ht hs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  have cases : t = 23 ∨ t = 41 ∨ t = 77 ∨ t = 113 ∨ t = 131 ∨ t = 167 ∨ t = 203 ∨ t = 221 ∨ t = 257 ∨ t = 293 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact progression23 23 (by decide)
  · exact progression41 41 (by decide)
  · exact progression77 77 (by decide)
  · exact progression113 113 (by decide)
  · exact progression131 131 (by decide)
  · exact progression167 167 (by decide)
  · exact progression203 203 (by decide)
  · exact progression221 221 (by decide)
  · exact progression257 257 (by decide)
  · exact progression293 293 (by decide)
