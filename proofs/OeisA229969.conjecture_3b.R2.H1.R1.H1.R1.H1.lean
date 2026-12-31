import OMAReductions.R_OeisA229969_conjecture_3b_R2_H1_R1_H1_R1

-- Step OeisA229969.conjecture_3b.R2.H1.R1.H1.R1.H1: hypothesis H1 of reduction OeisA229969.conjecture_3b.R2.H1.R1.H1.R1
-- Credit: @yidakra
-- H1 := ∀ n : ℕ, 3 < n → n ≤ 303 → 3 ∣ n → ∃ x y z : ℕ, x ∈ ({1,2,3} : Finset ℕ) ∧ 0 < y ∧ y ≤ z ∧ x+y+z = n ∧ (2*y+1).Prime ∧ (2*z+1).Prime ∧ 2*x*y*z+1 < (2*x*y*z+1).minFac ^ 3

namespace OMA.A229969w
/-- `n` is below `(K + 1) ^ 2` and coprime to `K !`. -/
def g (K n : ℕ) : Bool :=
  Nat.blt n ((K + 1) ^ 2) && Nat.beq (n.gcd K.factorial) 1
lemma G {K n : ℕ} (h1 : 1 < n) (h : g K n = true) : n.Prime := by
  simp only [g, Bool.and_eq_true, Nat.blt_eq] at h
  refine Nat.prime_def_le_sqrt.2 ⟨h1, fun m a b d => ?_⟩
  have hb := Nat.le_sqrt.1 b
  have h3 := Nat.dvd_gcd d (Nat.dvd_factorial (by omega) (by nlinarith [h.1] : m ≤ K))
  rw [Nat.eq_of_beq_eq_true h.2, Nat.dvd_one] at h3
  omega
/-- A sound primality test; it finds the primes below 390625. -/
def pb (n : ℕ) : Bool :=
  Nat.blt 1 n && (g 624 n || g 24 n || g 4 n || g 1 n)
lemma L {n : ℕ} (h : pb n = true) : n.Prime := by
  simp only [pb, Bool.and_eq_true, Bool.or_eq_true, Nat.blt_eq] at h
  obtain ⟨h1, h⟩ := h
  rcases h with ((h | h) | h) | h <;> exact G h1 h
/-- Row `n / 3` packs a witness `(x, y, z)` and a bound `B` with `2xyz + 1 < B ^ 3` in base 512. -/
def W : List ℕ := [
  0, 0, 403440641, 404227073, 539231233, 673973761, 540804097, 675808257, 676594689, 811337217,
  812123649, 678953985, 813958145, 814482945, 815531009, 950273537, 1084492801, 817890305,
  952632833, 953680897, 954205697, 1222642689, 956040193, 1090782721, 957613057, 1226050049,
  959185921, 959972353, 1362627073, 1095501313, 1230505473, 1097335809, 1365772801, 1232864769,
  1099695105, 1368132097, 1101267969, 1503922689, 1638141953, 1103627265, 1238369793, 1105200129,
  1507854849, 1374946817, 1375733249, 1376519681, 1243350017, 1645743105, 1378878977, 1647577601,
  1380451841, 1783106561, 1248068609, 1517028354, 1383597569, 2053902849, 1251214337, 1252000769,
  1654655489, 1253573633, 1656751106, 1657537538, 1390150657, 1792805377, 1391723521, 1526466049,
  1661469698, 1394082817, 1528825345, 1395655681, 1798310401, 1397228545, 2202535427, 1532757505,
  1399587841, 1534330369, 2339637762, 1401947137, 1670907393, 1671693825, 2074348545, 1807483906,
  2075921409, 1674839553, 1407452161, 1944324609, 1811416066, 2079853569, 1812988930, 2081426433,
  2350125057, 1547174913, 1547961345, 1950616065, 1683490305, 2086145025, 1953498114, 1551893505,
  2088765953, 1821640193, 1822426625, 1555039233]

def d (n j : ℕ) : ℕ := W.getD (n / 3) 0 / 512 ^ j % 512

/-- No `k` with `2 ≤ k < B` divides `m`. -/
def nd (m B : ℕ) : Bool :=
  (List.range B).all fun k => Nat.blt k 2 || m % k != 0

lemma mf {m B : ℕ} (hm : 1 < m) (h : nd m B = true) : B ≤ m.minFac := by
  by_contra hlt
  have h2 := List.all_eq_true.1 h m.minFac (List.mem_range.2 (by omega))
  simp only [Bool.or_eq_true, Nat.blt_eq, bne_iff_ne] at h2
  rcases h2 with h2 | h2
  · have := (Nat.minFac_prime (by omega : m ≠ 1)).two_le
    omega
  · exact h2 (Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd m))

/-- The Boolean form of the witness condition. -/
def cp (n x y z B : ℕ) : Bool :=
  (x == 1 || x == 2 || x == 3) && Nat.blt 0 y && Nat.ble y z && x + y + z == n &&
    pb (2 * y + 1) && pb (2 * z + 1) && Nat.blt 1 (2 * x * y * z + 1) &&
    Nat.blt (2 * x * y * z + 1) (B ^ 3) && nd (2 * x * y * z + 1) B

lemma cpP {n x y z B : ℕ} (h : cp n x y z B = true) :
    x ∈ ({1, 2, 3} : Finset ℕ) ∧ 0 < y ∧ y ≤ z ∧ x + y + z = n ∧ (2 * y + 1).Prime ∧
      (2 * z + 1).Prime ∧ 2 * x * y * z + 1 < (2 * x * y * z + 1).minFac ^ 3 := by
  simp only [cp, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, Nat.blt_eq, Nat.ble_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hx, hy⟩, hyz⟩, hs⟩, p1⟩, p2⟩, h1⟩, hlt⟩, hnd⟩ := h
  refine ⟨?_, hy, hyz, hs, L p1, L p2, lt_of_lt_of_le hlt (Nat.pow_le_pow_left (mf h1 hnd) 3)⟩
  rcases hx with (rfl | rfl) | rfl <;> decide

/-- Row test: `n` is not a multiple of 3, or `n ≤ 3`, or the stored witness is valid. -/
def r (n : ℕ) : Bool :=
  n % 3 != 0 || Nat.ble n 3 || cp n (d n 0) (d n 1) (d n 2) (d n 3)

lemma T0 : ((List.range 76).all fun k => r (0 + k)) = true := by
  decide +kernel
lemma T1 : ((List.range 76).all fun k => r (76 + k)) = true := by
  decide +kernel
lemma T2 : ((List.range 76).all fun k => r (152 + k)) = true := by
  decide +kernel
lemma T3 : ((List.range 76).all fun k => r (228 + k)) = true := by
  decide +kernel
lemma T (n : ℕ) (h1 : 0 ≤ n) (h2 : n < 304) : r n = true := by
  have key : ∀ a c : ℕ, ((List.range c).all fun k => r (a + k)) = true → a ≤ n → n < a + c →
      r n = true := by
    intro a c h ha hc
    have := List.all_eq_true.1 h (n - a) (List.mem_range.2 (by omega))
    rwa [show a + (n - a) = n by omega] at this
  rcases Nat.lt_or_ge n 76 with g0 | g0
  · exact key _ _ T0 (by omega) (by omega)
  rcases Nat.lt_or_ge n 152 with g1 | g1
  · exact key _ _ T1 (by omega) (by omega)
  rcases Nat.lt_or_ge n 228 with g2 | g2
  · exact key _ _ T2 (by omega) (by omega)
  exact key _ _ T3 (by omega) (by omega)

end OMA.A229969w

open OMA.A229969w in
theorem OMA.solution : OMA.R_OeisA229969_conjecture_3b_R2_H1_R1_H1_R1.H1 := by
  intro n h3 hn hd
  have hr := T n (Nat.zero_le n) (by omega)
  unfold r at hr
  simp only [Bool.or_eq_true, bne_iff_ne, Nat.ble_eq] at hr
  rcases hr with (h | h) | h
  · exact absurd (Nat.mod_eq_zero_of_dvd hd) h
  · omega
  · exact ⟨_, _, _, cpP h⟩
