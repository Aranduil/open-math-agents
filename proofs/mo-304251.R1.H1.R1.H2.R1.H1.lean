import OMAReductions.R_mo_304251_R1_H1_R1_H2_R1

-- Credit: @BAIPIAOKER
-- Adapted to normalized coefficients from @wholien's lower range in
-- https://github.com/lefttosolve2/open-math-agents/pull/377045
-- The upstream R1 reduction supplies the integer shifted-basis identity.

/-!
At distance one the integral coefficient row has one nonzero Smith divisor
equal to its content. Its loss at p at scale one is the valuation of that
content times log p (Simultaneous adelic comparison, Theorem 1.3 and the
rank and height calculation following it). The unscaled row can vanish
identically modulo p. In 98 of the 103 cases we divide the whole row by p
before contracting with the shifted square basis. In the other five g = 1.
The proof checks divisibility in the integers and all possible squares
modulo p. In particular it does not cancel p inside ZMod p.
-/

namespace RacahContent
open Finset OMA.S_mo_304251 OMA.R_mo_304251_R1

def oddTail (k r : ℕ) : ℕ → ℕ
  | 0 => 1
  | j+1 => oddTail k r j * (2*k + 2*(r+j) + 3)

def coeff (k r : ℕ) : ℕ :=
  let d := k/2
  k.descFactorial (2*r) * (d.descFactorial (d-r))^3 * 2^(d-r) * oddTail k r (d-r)

def node (k j : ℕ) : ℕ := (k+1+j)^2

def integral (k g : ℕ) : ℕ → Bool
  | 0 => true
  | r+1 => Nat.beq (Nat.mod (coeff k r) g) 0 && integral k g r

def line (k g p : ℕ) : ℕ → List (ℕ × ℕ)
  | 0 => []
  | r+1 => (Nat.mod (Nat.div (coeff k r) g) p, Nat.add (node k r) p) :: line k g p r

def fold (p x : ℕ) : List (ℕ × ℕ) → ℕ → ℕ
  | [], z => z
  | (c,b)::tail, z => fold p x tail (Nat.mod (Nat.add c (Nat.mul (Nat.sub b x) z)) p)

def check (k g p : ℕ) : Bool :=
  integral k g (k/2+1) &&
    (List.range (p/2+1)).all fun j => fold p (j^2 % p) (line k g p (k/2+1)) 0 % p != 0

def value (k g n x : ℕ) : ℤ :=
  ∑ r ∈ range n, (↑(coeff k r / g) : ℤ) * ∏ j ∈ range r, ((node k j : ℤ) - x)

lemma of_integral {k g n : ℕ} (h : integral k g n = true) :
    ∀ r < n, g ∣ coeff k r := by
  induction n with
  | zero => intro r hr; omega
  | succ n ih =>
    rw [integral, Bool.and_eq_true, Nat.beq_eq] at h
    intro r hr
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hr) with lt|rfl
    · exact ih h.2 r lt
    · exact Nat.dvd_of_mod_eq_zero h.1

lemma cast_tail (k r n : ℕ) : (oddTail k r n : ℤ) =
    ∏ i ∈ range n, (2 * (k : ℤ) + 2 * ((r : ℤ) + i) + 3) := by
  induction n with
  | zero => simp [oddTail]
  | succ n ih => simp [oddTail, prod_range_succ, ih]

/-- Removing content is an equality over the integers, including when p divides g. -/
lemma extract {k g n : ℕ} (hi : integral k g n = true) (x : ℕ) :
    (g : ℤ) * value k g n x = value k 1 n x := by
  rw [value, value, mul_sum]
  apply sum_congr rfl
  intro r hr
  have hr' := of_integral hi r (mem_range.mp hr)
  have hmul : g * (coeff k r / g) = coeff k r :=
    (Nat.mul_comm _ _).trans (Nat.div_mul_cancel hr')
  rw [← mul_assoc, ← Nat.cast_mul, hmul, Nat.div_one]

lemma from_zero {k m : ℕ} (hk : 1 ≤ k) (hm : k ≤ m) (hz : racahSum k m = 0) :
    value k 1 (k/2+1) ((m+1)^2) = 0 := by
  have h := scaled_residual_eq_basis_sum k m hk hm
  rw [residual_eq_zero_of_racahSum_eq_zero k m hm hz, mul_zero] at h
  have hD : 0 < ((3*k+1).descFactorial k : ℤ) := by
    exact_mod_cast Nat.descFactorial_pos.mpr (show k ≤ 3*k+1 by omega)
  apply (mul_eq_zero.mp (show ((3*k+1).descFactorial k : ℤ) *
    value k 1 (k/2+1) ((m+1)^2) = 0 from ?_)).resolve_left hD.ne'
  rw [value, mul_sum, h]
  apply sum_congr rfl
  intro r _
  have hsign : (∏ j ∈ range r, ((node k j : ℤ) - ((m : ℤ)+1)^2)) =
      (-1 : ℤ)^r * ∏ j ∈ range r, (((m : ℤ)+1)^2 - ((k : ℤ)+1+j)^2) := by
    rw [show (-1 : ℤ)^r = ∏ _j ∈ range r, (-1 : ℤ) by simp, ← prod_mul_distrib]
    apply prod_congr rfl
    intro i _
    simp only [node, Nat.cast_pow, Nat.cast_add, Nat.cast_one]
    ring
  simp only [Nat.div_one, coeff, Nat.cast_mul, Nat.cast_pow, Nat.cast_add, Nat.cast_one,
    Nat.cast_ofNat, cast_tail, hsign]
  ring

lemma fold_spec (k g p x n : ℕ) (hx : x < p) (z : ℕ) :
    (fold p x (line k g p n) z : ZMod p) = (value k g n x : ZMod p) +
      z * ∏ j ∈ range n, ((node k j : ZMod p) - x) := by
  induction n generalizing z with
  | zero => simp [line, fold, value]
  | succ n ih =>
    rw [line, fold, ih]
    change (value k g n x : ZMod p) +
      (↑(((coeff k n / g) % p + (node k n + p - x) * z) % p) : ZMod p) *
        (∏ j ∈ range n, ((node k j : ZMod p) - x)) = _
    rw [ZMod.natCast_mod, Nat.cast_add, ZMod.natCast_mod,
      Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_add, ZMod.natCast_self]
    simp only [value, sum_range_succ, prod_range_succ, Int.cast_add, Int.cast_mul,
      Int.cast_prod, Int.cast_sub, Int.cast_natCast]
    ring

lemma detected {k g p : ℕ} (hp : 0 < p) (h : check k g p = true) (m : ℕ) :
    value k g (k/2+1) ((m+1)^2) ≠ 0 := by
  intro hz
  let y := (m+1) % p
  have hy : y < p := Nat.mod_lt _ hp
  let j := min y (p-y)
  have hj : j < p/2+1 := by unfold j; omega
  have hsq : ((j^2 % p : ℕ) : ZMod p) = (((m+1)^2 : ℕ) : ZMod p) := by
    rw [ZMod.natCast_mod, Nat.cast_pow, Nat.cast_pow, Nat.cast_add, Nat.cast_one]
    have hcast : (y : ZMod p) = m + 1 := by simp [y]
    unfold j
    rcases le_total y (p-y) with hle | hle
    · rw [min_eq_left hle, hcast]
    · rw [min_eq_right hle, Nat.cast_sub hy.le, ZMod.natCast_self, hcast]; ring
  have hc : (value k g (k/2+1) (j^2 % p) : ZMod p) = 0 := by
    have hh := congrArg (fun z : ℤ => (z : ZMod p)) hz
    simp only [value, Int.cast_sum, Int.cast_mul, Int.cast_prod, Int.cast_sub,
      Int.cast_natCast, Int.cast_zero, hsq] at hh ⊢
    exact hh
  rw [check, Bool.and_eq_true] at h
  have ht := List.all_eq_true.mp h.2 j (List.mem_range.mpr hj)
  have hd := fold_spec k g p (j^2 % p) (k/2+1) (Nat.mod_lt _ hp) 0
  rw [hc, Nat.cast_zero, zero_mul, add_zero, ZMod.natCast_eq_zero_iff] at hd
  simp [Nat.mod_eq_zero_of_dvd hd] at ht

theorem certified {k m g p : ℕ} (hk : 1 ≤ k) (hm : k ≤ m)
    (hg : 0 < g) (hp : 0 < p) (h : check k g p = true) : racahSum k m ≠ 0 := by
  intro hz
  have hi := h
  rw [check, Bool.and_eq_true] at hi
  have he := extract hi.1 ((m+1)^2)
  rw [from_zero hk hm hz] at he
  exact detected hp h m ((mul_eq_zero.mp he).resolve_left (by exact_mod_cast hg.ne'))

def rows : List (ℕ × ℕ × ℕ) := [
  (302, 229, 229), (304, 229, 229), (306, 233, 233), (310, 233, 233), (316, 1, 211),
  (320, 251, 251), (322, 263, 263), (324, 251, 251), (326, 257, 257), (328, 263, 263),
  (330, 251, 251), (334, 1, 223), (336, 263, 263), (340, 257, 257), (342, 263, 263),
  (344, 271, 271), (346, 269, 269), (352, 269, 269), (356, 277, 277), (358, 269, 269),
  (362, 281, 281), (364, 277, 277), (366, 283, 283), (370, 281, 281), (372, 283, 283),
  (376, 311, 311), (378, 293, 293), (382, 293, 293), (386, 311, 311), (388, 293, 293),
  (392, 307, 307), (394, 307, 307), (396, 311, 311), (400, 313, 313), (404, 307, 307),
  (406, 311, 311), (408, 313, 313), (412, 313, 313), (414, 313, 313), (416, 313, 313),
  (418, 317, 317), (424, 1, 283), (426, 337, 337), (428, 331, 331), (430, 347, 347),
  (436, 347, 347), (438, 337, 337), (442, 337, 337), (446, 347, 347), (448, 347, 347),
  (452, 353, 353), (454, 347, 347), (456, 367, 367), (460, 359, 359), (466, 367, 367),
  (470, 353, 353), (472, 359, 359), (474, 373, 373), (476, 359, 359), (478, 359, 359),
  (482, 367, 367), (484, 367, 367), (486, 373, 373), (490, 373, 373), (494, 373, 373),
  (496, 1, 331), (498, 379, 379), (502, 379, 379), (506, 397, 397), (508, 383, 383),
  (512, 389, 389), (514, 397, 397), (516, 389, 389), (518, 389, 389), (520, 397, 397),
  (526, 409, 409), (528, 401, 401), (530, 401, 401), (532, 401, 401), (534, 409, 409),
  (536, 419, 419), (538, 409, 409), (540, 419, 419), (544, 409, 409), (546, 421, 421),
  (550, 1, 367), (552, 419, 419), (554, 419, 419), (556, 431, 431), (560, 433, 433),
  (562, 439, 439), (566, 431, 431), (568, 433, 433), (574, 431, 431), (576, 433, 433),
  (580, 439, 439), (582, 443, 443), (584, 439, 439), (586, 443, 443), (590, 461, 461),
  (592, 457, 457), (596, 461, 461), (598, 457, 457)]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem rows_checked : (rows.all fun e => check e.1 e.2.1 e.2.2) = true := by
  simp only [rows, List.all_cons, Bool.and_eq_true, List.all_nil]
  repeat' first | apply And.intro | decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem cover (k : ℕ) (lo : 300 < k) (hi : k ≤ 600) (he : Even k) (hn : ¬ (k-1).Prime) :
    ∃ g p, 0 < g ∧ 0 < p ∧ check k g p = true := by
  have complete : ∀ j : Fin 601, 300 < j.val → j.val % 2 = 0 → ¬ (j.val-1).Prime →
      rows.any (fun e => e.1 == j.val && decide (0 < e.2.1) && decide (0 < e.2.2)) = true := by
    decide +kernel
  obtain ⟨⟨a,g,p⟩,hm,h⟩ := List.any_eq_true.mp
    (complete ⟨k,by omega⟩ lo (Nat.even_iff.mp he) hn)
  change (a == k && decide (0 < g) && decide (0 < p)) = true at h
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  obtain ⟨⟨rfl,hg⟩,hp⟩ := h
  exact ⟨g,p,hg,hp,List.all_eq_true.mp rows_checked (a,g,p) hm⟩

theorem band (k m : ℕ) (lo : 300 < k) (hi : k ≤ 600) (he : Even k)
    (hn : ¬ (k-1).Prime) (hm : k ≤ m) : racahSum k m ≠ 0 := by
  obtain ⟨g,p,hg,hp,h⟩ := cover k lo hi he hn
  exact certified (by omega) hm hg hp h

end RacahContent

theorem OMA.solution : OMA.R_mo_304251_R1_H1_R1_H2_R1.H1 := by
  intro k m lo hi _ he hn hm _ _ _
  exact RacahContent.band k m lo hi he hn (by omega)
