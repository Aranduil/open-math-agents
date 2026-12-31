import OMAReductions.R_oeis_a352991_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1

-- Source: https://oeis.org/A001292 and https://oeis.org/A352991
-- Credit: the prefix decomposition and fifth-power residue masks are adapted from
-- proofs/oeis-a352991.R1.H2.R1.H2.R2.H2.R1.H2.R1.H1.lean (PR #404518).
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/15697e3cdcdda372593d30d5a5fac43cba4c19dc/proofs/oeis-a352991.R1.H2.R1.H2.R2.H2.R1.H2.R1.H1.lean
/-!
For each prefix keep its value and its decimal scale modulo a common
multiple of the test moduli. The cut after r entries has residue
A(m) W(r) + (1 - W(m)) A(r). This formula works across the change from
three to four digits. We enumerate cuts by their last two digits, using
only the mod 9 and mod 100 conditions of the reduction.
-/

open OMA.S_oeis_a352991 (concat)
open OMA.R_oeis_a352991_R1 (concat_snoc range'_snoc)
open OMA.R_oeis_a352991_R1_H2_R1 (concat_append)

namespace RotationSieve

private def modulus : ℕ := 4182230628909121261

private def radix (n : ℕ) : ℕ :=
  if n < 10 then 10 else if n < 100 then 100 else if n < 1000 then 1000 else 10000

private def value : ℕ → ℕ
  | 0 => 0
  | n+1 => (n+1 + radix (n+1) * value n) % modulus

private def scale : ℕ → ℕ
  | 0 => 1
  | n+1 => (radix (n+1) * scale n) % modulus

private def cut (m r : ℕ) : ℕ :=
  scale r * value m + (modulus + 1 - scale m) * value r

private def mask (p : ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => mask p i ||| (1 <<< (i^5 % p))

private def miss (p v : ℕ) : Bool := !(mask p p).testBit (v%p)

private def reject (v : ℕ) : Bool :=
  miss 11 v || miss 31 v || miss 41 v || miss 61 v || miss 71 v ||
  miss 101 v || miss 131 v || miss 151 v || miss 181 v || miss 191 v

private def endings : List ℕ := [0,1,7,24,25,32,43,49,51,57,68,75,76,93,99]

private def cuts : List ℕ :=
  List.range 10 ++ (List.range 12).flatMap fun i => endings.map fun s => 100*i+s

private def row (m : ℕ) : Bool :=
  !decide (m%9 ∈ ([0,1,4,7,8] : List ℕ)) ||
    cuts.all (fun r => decide (m ≤ r) || reject (cut m r))

private def shift (l : List ℕ) : ℕ :=
  10 ^ (l.reverse.flatMap (Nat.digits 10)).length

private theorem radix_eq (n : ℕ) (lo : 1 ≤ n) (hi : n < 10000) :
    10 ^ (Nat.digits 10 n).length = radix n := by
  unfold radix
  have len (k : ℕ) (a : 10^k ≤ n) (b : n < 10^(k+1)) :
      (Nat.digits 10 n).length = k + 1 := by
    have h := (Nat.lt_digits_length_iff (b := 10) (k := k) (by decide) n).mpr a
    have e := (Nat.digits_length_le_iff (b := 10) (k := k+1) (by decide) n).mpr b
    omega
  split
  · rw [len 0 (by omega) (by omega)]; rfl
  split
  · rw [len 1 (by omega) (by omega)]; rfl
  split
  · rw [len 2 (by omega) (by omega)]; rfl
  · rw [len 3 (by omega) (by omega)]; rfl

private theorem shift_append (l t : List ℕ) : shift (l ++ t) = shift t * shift l := by
  simp only [shift, List.reverse_append, List.flatMap_append, List.length_append, pow_add]

private theorem prefix_mod (m : ℕ) (hm : m < 10000) :
    concat (List.range' 1 m) ≡ value m [MOD modulus] ∧
    shift (List.range' 1 m) ≡ scale m [MOD modulus] := by
  induction m with
  | zero => exact ⟨.rfl, .rfl⟩
  | succ m ih =>
    obtain ⟨a,b⟩ := ih (by omega)
    have w := radix_eq (m+1) (by omega) hm
    have s : shift [m+1] = radix (m+1) := by simpa [shift] using w
    rw [range'_snoc, concat_snoc, w, shift_append, s, value, scale]
    exact ⟨(Nat.ModEq.rfl.add (a.mul_left _)).trans (Nat.mod_modEq _ _).symm,
      (b.mul_left _).trans (Nat.mod_modEq _ _).symm⟩

private theorem cut_identity (m r : ℕ) (hr : r < m) :
    concat ((List.range' 1 m).rotate r) + shift (List.range' 1 m) * concat (List.range' 1 r) =
    shift (List.range' 1 r) * concat (List.range' 1 m) + concat (List.range' 1 r) := by
  let l := List.range' 1 m
  have decomp : l = List.range' 1 r ++ l.drop r := by
    have t := (List.take_append_drop r (List.range' 1 m)).symm
    rw [List.take_range'_of_length_ge (by omega)] at t
    exact t
  have join (s t : List ℕ) : concat (s ++ t) = concat t + shift t * concat s :=
    concat_append _ _
  have A := (congrArg concat decomp).trans (join _ _)
  have W := (congrArg shift decomp).trans (shift_append _ _)
  rw [List.rotate_eq_drop_append_take (by simp; omega),
    List.take_range'_of_length_ge (by omega), join]
  dsimp only [l] at A W
  rw [A, W]
  ring

private theorem cut_mod (m r : ℕ) (hr : r < m) (hm : m < 10000) :
    concat ((List.range' 1 m).rotate r) ≡ cut m r [MOD modulus] := by
  obtain ⟨am,wm⟩ := prefix_mod m hm
  obtain ⟨ar,wr⟩ := prefix_mod r (by omega)
  apply Nat.ModEq.add_right_cancel (wm.mul ar)
  rw [cut_identity m r hr]
  apply ((wr.mul am).add ar).trans
  have bd : scale m ≤ modulus + 1 := by
    cases m with
    | zero => rw [scale]; omega
    | succ i => rw [scale]; exact (Nat.mod_lt _ (by decide : 0 < modulus)).le.trans (by omega)
  rw [cut, add_assoc, ← add_mul, Nat.sub_add_cancel bd, add_mul, one_mul]
  have vanish : modulus * value r ≡ 0 [MOD modulus] :=
    Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right _ _)
  exact Nat.ModEq.rfl.add (by simpa only [zero_add] using
    (vanish.symm.add (Nat.ModEq.rfl (a := value r))))

private theorem marked (p b i : ℕ) (h : b < i) :
    (mask p i).testBit (b^5 % p) = true := by
  induction i with
  | zero => omega
  | succ i ih =>
    rw [mask, Nat.testBit_or, Bool.or_eq_true]
    by_cases e : b = i
    · right
      subst b
      rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow]
      simp
    exact Or.inl (ih (by omega))

private theorem sound {p v b : ℕ} (hp : 0 < p) (hd : p ∣ modulus)
    (hb : b ^ 5 ≡ v [MOD modulus]) (h : miss p v = true) : False := by
  have z := marked p (b % p) p (Nat.mod_lt _ hp)
  have e : b^5 % p = v % p := hb.of_dvd hd
  rw [← Nat.pow_mod, e] at z
  simp [miss,z] at h

private theorem excluded {v b : ℕ} (h : reject v = true) (hb : b ^ 5 ≡ v [MOD modulus]) :
    False := by
  simp only [reject, Bool.or_eq_true] at h
  rcases h with ((((((((h|h)|h)|h)|h)|h)|h)|h)|h)|h <;> exact sound (by decide) (by decide) hb h

private theorem listed (r : ℕ) (hr : r < 1200)
    (hs : 10 ≤ r → r % 100 ∈ endings) : r ∈ cuts := by
  rw [cuts, List.mem_append]
  by_cases h : r < 10
  · exact Or.inl (List.mem_range.mpr h)
  refine Or.inr (List.mem_flatMap.mpr ⟨r/100, List.mem_range.mpr (by omega), ?_⟩)
  exact List.mem_map.mpr ⟨r%100, hs (by omega), Nat.div_add_mod r 100⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem block601 : ∀ i : Fin 60, row (601 + i.val) = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem block661 : ∀ i : Fin 60, row (661 + i.val) = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem block721 : ∀ i : Fin 60, row (721 + i.val) = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem block781 : ∀ i : Fin 60, row (781 + i.val) = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem block841 : ∀ i : Fin 60, row (841 + i.val) = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem block901 : ∀ i : Fin 60, row (901 + i.val) = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem block961 : ∀ i : Fin 60, row (961 + i.val) = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem block1021 : ∀ i : Fin 60, row (1021 + i.val) = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem block1081 : ∀ i : Fin 60, row (1081 + i.val) = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem block1141 : ∀ i : Fin 60, row (1141 + i.val) = true := by
  decide +kernel

set_option maxHeartbeats 2000000 in
private theorem checked (m : ℕ) (lo : 600 < m) (hi : m ≤ 1200) : row m = true := by
  by_cases h601 : m < 661
  · have z : row (601 + (m - 601)) = true := block601 ⟨m - 601, by omega⟩
    rwa [show 601 + (m - 601) = m by omega] at z
  by_cases h661 : m < 721
  · have z : row (661 + (m - 661)) = true := block661 ⟨m - 661, by omega⟩
    rwa [show 661 + (m - 661) = m by omega] at z
  by_cases h721 : m < 781
  · have z : row (721 + (m - 721)) = true := block721 ⟨m - 721, by omega⟩
    rwa [show 721 + (m - 721) = m by omega] at z
  by_cases h781 : m < 841
  · have z : row (781 + (m - 781)) = true := block781 ⟨m - 781, by omega⟩
    rwa [show 781 + (m - 781) = m by omega] at z
  by_cases h841 : m < 901
  · have z : row (841 + (m - 841)) = true := block841 ⟨m - 841, by omega⟩
    rwa [show 841 + (m - 841) = m by omega] at z
  by_cases h901 : m < 961
  · have z : row (901 + (m - 901)) = true := block901 ⟨m - 901, by omega⟩
    rwa [show 901 + (m - 901) = m by omega] at z
  by_cases h961 : m < 1021
  · have z : row (961 + (m - 961)) = true := block961 ⟨m - 961, by omega⟩
    rwa [show 961 + (m - 961) = m by omega] at z
  by_cases h1021 : m < 1081
  · have z : row (1021 + (m - 1021)) = true := block1021 ⟨m - 1021, by omega⟩
    rwa [show 1021 + (m - 1021) = m by omega] at z
  by_cases h1081 : m < 1141
  · have z : row (1081 + (m - 1081)) = true := block1081 ⟨m - 1081, by omega⟩
    rwa [show 1081 + (m - 1081) = m by omega] at z
  by_cases h1141 : m < 1201
  · have z : row (1141 + (m - 1141)) = true := block1141 ⟨m - 1141, by omega⟩
    rwa [show 1141 + (m - 1141) = m by omega] at z
  omega

end RotationSieve

open RotationSieve in
theorem OMA.solution : OMA.R_oeis_a352991_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1.H1 := by
  intro m r x b lo hi _ hr hx hm _ _ _ _ suffix eq
  have mem := listed r (by omega) (by
    intro h
    rw [if_neg (by omega : r ≠ 0)] at hx
    subst x
    exact suffix h)
  have rows := checked m lo hi
  simp only [row, decide_eq_true hm, Bool.not_true, Bool.false_or] at rows
  have test := List.all_eq_true.mp rows r mem
  have hit := cut_mod m r hr (by omega)
  rw [eq] at hit
  apply excluded _ hit
  simpa only [decide_eq_false (not_le.mpr hr), Bool.false_or] using test

