import OMAReductions.R_oeis_a265733_R1_H2_R1_H2_R1_H2_R1

-- Problem: oeis-a265733.R1.H2.R1.H2.R1.H2.R1.H1
-- Credit: @parton69
-- Uses: @mattdax for the counting and congruence lemmas adapted below
-- from #364048 (Apache-2.0), @Air-crypto for the representation and
-- original sieve, @walterreade for the split at length 2040.
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/364048 (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/babe97c13cd7b80d08bf0f3668d884bd0b85e2b1/reductions/oeis-a265733.R1.lean
-- Source: https://lefttosolve.com/r/164732
-- Source: https://oeis.org/A265733

-- At 1188, 1260 and 1980 the old count no longer suffices. Add
-- 127, 227, 277, 281, 283, 293, 311, 317, 337 and 347 to the sieve.
-- This leaves at least 16 slots to spare on the entire new interval.
open OMA.S_oeis_a265733 (a)
open private rep raw rep_formula ofDigits_almost_ones from OMAReductions.R_oeis_a265733_R1

open Finset
private def M : ℕ := 781447659679935940811220307651831181784182874899659253912017120113070722214036180059977578534824874961653089809707027980110734601765642662421433091743
private def digitCount (r w : ℕ) : ℕ :=
  ((range 10).filter (fun d : ℕ => d ≠ 1 ∧ Int.gcd ((r:ℤ)+((d:ℤ)-1)*(w:ℤ)) (M:ℤ) = 1)).card
-- Unroll the nine allowed changes before doing the length recursion.
private def termWeight (r w j : ℕ) : ℕ :=
  if Int.gcd ((r:ℤ)+((j:ℤ)-1)*(w:ℤ)) (M:ℤ) = 1 then 1 else 0
private def countFast (r w : ℕ) : ℕ :=
  termWeight r w 0 + termWeight r w 2 + termWeight r w 3 +
  termWeight r w 4 + termWeight r w 5 + termWeight r w 6 +
  termWeight r w 7 + termWeight r w 8 + termWeight r w 9

private lemma countFast_eq (r w : ℕ) : countFast r w = digitCount r w := by
  unfold digitCount countFast termWeight
  rw [card_filter, show (10 : ℕ) = 0 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 by rfl]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]
  norm_num

private def walk (r : ℕ) : ℕ → ℕ × ℕ
  | 0 => (1, 0)
  | n+1 =>
    let t := walk r n
    ((t.1 * 10) % M, t.2 + countFast r t.1)
private lemma walk_spec (r n : ℕ) :
    (walk r n).1 = 10^n % M ∧
    (walk r n).2 = ∑ i ∈ range n, digitCount r (10^i % M) := by
  induction n with
  | zero => simp [walk, M]
  | succ n ih =>
    rcases ih with ⟨hw,hc⟩
    simp only [walk, countFast_eq, hw,hc,pow_succ, Finset.sum_range_succ]
    exact ⟨by simpa only [show 10 % M = 10 by decide] using Nat.mod_mul_mod (10^n) 10 M, trivial⟩
private lemma coprime_M {p : ℕ} (hp : p.Prime) (h : 457 < p) : p.Coprime M := by
  have hq (q : ℕ) (hqp : q < p) (hq : 0 < q) : p.Coprime q := by
    apply (hp.coprime_iff_not_dvd).2
    exact Nat.not_dvd_of_pos_of_lt hq hqp
  change p.Coprime (3 * 7 * 11 * 13 * 17 * 19 * 23 * 29 * 31 * 37 * 41 * 43 * 47 * 53 * 59 * 61 * 67 * 71 * 73 * 79 * 83 * 89 * 97 * 101 * 103 * 107 * 109 * 113 * 131 * 137 * 139 * 149 * 151 * 157 * 163 * 167 * 173 * 179 * 181 * 191 * 193 * 197 * 199 * 211 * 223 * 229 * 233 * 239 * 241 * 251 * 257 * 263 * 269 * 271 * 307 * 313 * 331 * 353 * 359 * 401 * 449 * 457 * 127 * 227 * 277 * 281 * 283 * 293 * 311 * 317 * 337 * 347)
  repeat' apply Nat.Coprime.mul_right
  all_goals apply hq <;> omega
private lemma mod_raw (r i d : ℕ) :
    Int.gcd ((r:ℤ)+((d:ℤ)-1)*(10:ℤ)^i) (M:ℤ) =
    Int.gcd (((r%M:ℕ):ℤ)+((d:ℤ)-1)*((10^i%M:ℕ):ℤ)) (M:ℤ) := by
  have h1 : (r:ℤ) ≡ ((r%M:ℕ):ℤ) [ZMOD (M:ℤ)] := by
    exact_mod_cast (Nat.mod_modEq r M).symm
  have h2 : (10:ℤ)^i ≡ ((10^i%M:ℕ):ℤ) [ZMOD (M:ℤ)] := by
    exact_mod_cast (Nat.mod_modEq (10^i) M).symm
  have he := h1.add ((Int.ModEq.refl ((d:ℤ)-1)).mul h2)
  simp only [Int.ModEq] at he
  simp only [← Int.gcd_emod ((r:ℤ)+((d:ℤ)-1)*(10:ℤ)^i), he, Int.gcd_emod]
private lemma card_bound_ext (n : ℕ) (hn : 4 ≤ n) :
    OMA.S_oeis_a265733.a n ≤ 1 + (walk (rep n % M) n).2 := by
  let r := rep n % M
  let good := ((range n) ×ˢ range 10).filter (fun (i,d) => d ≠ 1 ∧ Int.gcd ((r:ℤ)+((d:ℤ)-1)*((10^i%M:ℕ):ℤ)) (M:ℤ) = 1)
  let image := good.image (fun (i,d) => (raw n i d).toNat)
  have hcard : good.card = (walk r n).2 := by
    rw [(walk_spec r n).2]
    unfold good digitCount
    rw [card_filter, sum_product]
    simp_rw [card_filter]
  unfold OMA.S_oeis_a265733.a
  calc
    _ ≤ (insert (rep n) image).card := by
      apply card_le_card
      intro p hp
      rcases Finset.mem_filter.mp hp with ⟨hpm,hprime,hcount⟩
      obtain ⟨hlo,hhi⟩ := mem_Ico.mp hpm
      have hd : (Nat.digits 10 p).length = n := by
        have h1 := (Nat.digits_length_le_iff (by decide : 1 < 10) p).2 hhi
        have h2 := (Nat.lt_digits_length_iff (by decide : 1 < 10) p).2 hlo
        omega
      have hdl : (Nat.digits 10 p).length ≤ (Nat.digits 10 p).count 1 + 1 := by omega
      rcases ofDigits_almost_ones (Nat.digits 10 p) hdl
        (fun d hm => Nat.digits_lt_base (by decide : 1 < 10) hm) with h | ⟨i,d,hi,hd',hd1,he⟩
      · change (@Nat.ofDigits ℕ _ 10 (Nat.digits 10 p) : ℤ) = _ at h
        rw [Nat.ofDigits_digits, hd] at h
        exact mem_insert.mpr (Or.inl (by exact_mod_cast h))
      · change (@Nat.ofDigits ℕ _ 10 (Nat.digits 10 p) : ℤ) = _ at he
        rw [Nat.ofDigits_digits, hd] at he
        have hpbig : 457 < p := by
          have hpow : 10^3 ≤ 10^(n-1) := Nat.pow_le_pow_right (by decide) (by omega)
          omega
        have hc := (coprime_M hprime hpbig).gcd_eq_one
        have hok : Int.gcd ((r:ℤ)+((d:ℤ)-1)*((10^i%M:ℕ):ℤ)) (M:ℤ) = 1 := by
          change Int.gcd ((((rep n) % M : ℕ):ℤ)+((d:ℤ)-1)*((10^i%M:ℕ):ℤ)) (M:ℤ) = 1
          rw [← mod_raw (rep n) i d]
          change Int.gcd (raw n i d) (M:ℤ) = 1
          simp only [← he, Int.gcd_natCast_natCast, hc]
        apply mem_insert_of_mem
        apply mem_image.mpr
        refine ⟨(i,d), ?_, ?_⟩
        · simpa [good,mem_filter,mem_product,mem_range,hd] using
            (show (i < n ∧ d < 10) ∧ d ≠ 1 ∧ Int.gcd ((r:ℤ)+((d:ℤ)-1)*((10^i%M:ℕ):ℤ)) (M:ℤ) = 1 from ⟨⟨by omega,hd'⟩,hd1,hok⟩)
        · simp [← he]
    _ ≤ image.card + 1 := card_insert_le _ _
    _ ≤ 1 + (walk r n).2 := by
      have h := card_image_le (s := good) (f := fun (i,d) => (raw n i d).toNat)
      change image.card ≤ good.card at h
      omega

private lemma rep_closed (n : ℕ) : rep n = (10^n-1)/9 := by
  have h := rep_formula n
  omega
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem numeric_1026 :
    1 + (walk (((10^1026-1)/9)%M) 1026).2 + 16 ≤ 4*1026 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem numeric_1032 :
    1 + (walk (((10^1032-1)/9)%M) 1032).2 + 16 ≤ 4*1032 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem numeric_1038 :
    1 + (walk (((10^1038-1)/9)%M) 1038).2 + 16 ≤ 4*1038 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem numeric_1044 :
    1 + (walk (((10^1044-1)/9)%M) 1044).2 + 16 ≤ 4*1044 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem numeric_1050 :
    1 + (walk (((10^1050-1)/9)%M) 1050).2 + 16 ≤ 4*1050 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem numeric_1056 :
    1 + (walk (((10^1056-1)/9)%M) 1056).2 + 16 ≤ 4*1056 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem numeric_1062 :
    1 + (walk (((10^1062-1)/9)%M) 1062).2 + 16 ≤ 4*1062 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem numeric_1068 :
    1 + (walk (((10^1068-1)/9)%M) 1068).2 + 16 ≤ 4*1068 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem numeric_1074 :
    1 + (walk (((10^1074-1)/9)%M) 1074).2 + 16 ≤ 4*1074 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem numeric_1080 :
    1 + (walk (((10^1080-1)/9)%M) 1080).2 + 16 ≤ 4*1080 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem numeric_1086 :
    1 + (walk (((10^1086-1)/9)%M) 1086).2 + 16 ≤ 4*1086 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem numeric_1092 :
    1 + (walk (((10^1092-1)/9)%M) 1092).2 + 16 ≤ 4*1092 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem numeric_1098 :
    1 + (walk (((10^1098-1)/9)%M) 1098).2 + 16 ≤ 4*1098 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem numeric_1104 :
    1 + (walk (((10^1104-1)/9)%M) 1104).2 + 16 ≤ 4*1104 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem numeric_1110 :
    1 + (walk (((10^1110-1)/9)%M) 1110).2 + 16 ≤ 4*1110 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem numeric_1116 :
    1 + (walk (((10^1116-1)/9)%M) 1116).2 + 16 ≤ 4*1116 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem numeric_1122 :
    1 + (walk (((10^1122-1)/9)%M) 1122).2 + 16 ≤ 4*1122 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem numeric_1128 :
    1 + (walk (((10^1128-1)/9)%M) 1128).2 + 16 ≤ 4*1128 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem numeric_1134 :
    1 + (walk (((10^1134-1)/9)%M) 1134).2 + 16 ≤ 4*1134 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem numeric_1140 :
    1 + (walk (((10^1140-1)/9)%M) 1140).2 + 16 ≤ 4*1140 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem numeric_1146 :
    1 + (walk (((10^1146-1)/9)%M) 1146).2 + 16 ≤ 4*1146 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem numeric_1152 :
    1 + (walk (((10^1152-1)/9)%M) 1152).2 + 16 ≤ 4*1152 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem numeric_1158 :
    1 + (walk (((10^1158-1)/9)%M) 1158).2 + 16 ≤ 4*1158 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem numeric_1164 :
    1 + (walk (((10^1164-1)/9)%M) 1164).2 + 16 ≤ 4*1164 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem numeric_1170 :
    1 + (walk (((10^1170-1)/9)%M) 1170).2 + 16 ≤ 4*1170 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem numeric_1176 :
    1 + (walk (((10^1176-1)/9)%M) 1176).2 + 16 ≤ 4*1176 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem numeric_1182 :
    1 + (walk (((10^1182-1)/9)%M) 1182).2 + 16 ≤ 4*1182 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem numeric_1188 :
    1 + (walk (((10^1188-1)/9)%M) 1188).2 + 16 ≤ 4*1188 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem numeric_1194 :
    1 + (walk (((10^1194-1)/9)%M) 1194).2 + 16 ≤ 4*1194 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem numeric_1200 :
    1 + (walk (((10^1200-1)/9)%M) 1200).2 + 16 ≤ 4*1200 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem numeric_1206 :
    1 + (walk (((10^1206-1)/9)%M) 1206).2 + 16 ≤ 4*1206 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem numeric_1212 :
    1 + (walk (((10^1212-1)/9)%M) 1212).2 + 16 ≤ 4*1212 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem numeric_1218 :
    1 + (walk (((10^1218-1)/9)%M) 1218).2 + 16 ≤ 4*1218 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem numeric_1224 :
    1 + (walk (((10^1224-1)/9)%M) 1224).2 + 16 ≤ 4*1224 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem numeric_1230 :
    1 + (walk (((10^1230-1)/9)%M) 1230).2 + 16 ≤ 4*1230 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem numeric_1236 :
    1 + (walk (((10^1236-1)/9)%M) 1236).2 + 16 ≤ 4*1236 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem numeric_1242 :
    1 + (walk (((10^1242-1)/9)%M) 1242).2 + 16 ≤ 4*1242 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem numeric_1248 :
    1 + (walk (((10^1248-1)/9)%M) 1248).2 + 16 ≤ 4*1248 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem numeric_1254 :
    1 + (walk (((10^1254-1)/9)%M) 1254).2 + 16 ≤ 4*1254 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem numeric_1260 :
    1 + (walk (((10^1260-1)/9)%M) 1260).2 + 16 ≤ 4*1260 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem numeric_1266 :
    1 + (walk (((10^1266-1)/9)%M) 1266).2 + 16 ≤ 4*1266 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem numeric_1272 :
    1 + (walk (((10^1272-1)/9)%M) 1272).2 + 16 ≤ 4*1272 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem numeric_1278 :
    1 + (walk (((10^1278-1)/9)%M) 1278).2 + 16 ≤ 4*1278 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem numeric_1284 :
    1 + (walk (((10^1284-1)/9)%M) 1284).2 + 16 ≤ 4*1284 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem numeric_1290 :
    1 + (walk (((10^1290-1)/9)%M) 1290).2 + 16 ≤ 4*1290 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem numeric_1296 :
    1 + (walk (((10^1296-1)/9)%M) 1296).2 + 16 ≤ 4*1296 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem numeric_1302 :
    1 + (walk (((10^1302-1)/9)%M) 1302).2 + 16 ≤ 4*1302 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem numeric_1308 :
    1 + (walk (((10^1308-1)/9)%M) 1308).2 + 16 ≤ 4*1308 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem numeric_1314 :
    1 + (walk (((10^1314-1)/9)%M) 1314).2 + 16 ≤ 4*1314 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem numeric_1320 :
    1 + (walk (((10^1320-1)/9)%M) 1320).2 + 16 ≤ 4*1320 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem numeric_1326 :
    1 + (walk (((10^1326-1)/9)%M) 1326).2 + 16 ≤ 4*1326 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem numeric_1332 :
    1 + (walk (((10^1332-1)/9)%M) 1332).2 + 16 ≤ 4*1332 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem numeric_1338 :
    1 + (walk (((10^1338-1)/9)%M) 1338).2 + 16 ≤ 4*1338 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem numeric_1344 :
    1 + (walk (((10^1344-1)/9)%M) 1344).2 + 16 ≤ 4*1344 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem numeric_1350 :
    1 + (walk (((10^1350-1)/9)%M) 1350).2 + 16 ≤ 4*1350 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem numeric_1356 :
    1 + (walk (((10^1356-1)/9)%M) 1356).2 + 16 ≤ 4*1356 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem numeric_1362 :
    1 + (walk (((10^1362-1)/9)%M) 1362).2 + 16 ≤ 4*1362 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem numeric_1368 :
    1 + (walk (((10^1368-1)/9)%M) 1368).2 + 16 ≤ 4*1368 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem numeric_1374 :
    1 + (walk (((10^1374-1)/9)%M) 1374).2 + 16 ≤ 4*1374 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem numeric_1380 :
    1 + (walk (((10^1380-1)/9)%M) 1380).2 + 16 ≤ 4*1380 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem numeric_1386 :
    1 + (walk (((10^1386-1)/9)%M) 1386).2 + 16 ≤ 4*1386 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem numeric_1392 :
    1 + (walk (((10^1392-1)/9)%M) 1392).2 + 16 ≤ 4*1392 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem numeric_1398 :
    1 + (walk (((10^1398-1)/9)%M) 1398).2 + 16 ≤ 4*1398 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem numeric_1404 :
    1 + (walk (((10^1404-1)/9)%M) 1404).2 + 16 ≤ 4*1404 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem numeric_1410 :
    1 + (walk (((10^1410-1)/9)%M) 1410).2 + 16 ≤ 4*1410 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem numeric_1416 :
    1 + (walk (((10^1416-1)/9)%M) 1416).2 + 16 ≤ 4*1416 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem numeric_1422 :
    1 + (walk (((10^1422-1)/9)%M) 1422).2 + 16 ≤ 4*1422 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem numeric_1428 :
    1 + (walk (((10^1428-1)/9)%M) 1428).2 + 16 ≤ 4*1428 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem numeric_1434 :
    1 + (walk (((10^1434-1)/9)%M) 1434).2 + 16 ≤ 4*1434 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem numeric_1440 :
    1 + (walk (((10^1440-1)/9)%M) 1440).2 + 16 ≤ 4*1440 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem numeric_1446 :
    1 + (walk (((10^1446-1)/9)%M) 1446).2 + 16 ≤ 4*1446 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem numeric_1452 :
    1 + (walk (((10^1452-1)/9)%M) 1452).2 + 16 ≤ 4*1452 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem numeric_1458 :
    1 + (walk (((10^1458-1)/9)%M) 1458).2 + 16 ≤ 4*1458 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem numeric_1464 :
    1 + (walk (((10^1464-1)/9)%M) 1464).2 + 16 ≤ 4*1464 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem numeric_1470 :
    1 + (walk (((10^1470-1)/9)%M) 1470).2 + 16 ≤ 4*1470 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem numeric_1476 :
    1 + (walk (((10^1476-1)/9)%M) 1476).2 + 16 ≤ 4*1476 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem numeric_1482 :
    1 + (walk (((10^1482-1)/9)%M) 1482).2 + 16 ≤ 4*1482 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem numeric_1488 :
    1 + (walk (((10^1488-1)/9)%M) 1488).2 + 16 ≤ 4*1488 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem numeric_1494 :
    1 + (walk (((10^1494-1)/9)%M) 1494).2 + 16 ≤ 4*1494 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem numeric_1500 :
    1 + (walk (((10^1500-1)/9)%M) 1500).2 + 16 ≤ 4*1500 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem numeric_1506 :
    1 + (walk (((10^1506-1)/9)%M) 1506).2 + 16 ≤ 4*1506 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem numeric_1512 :
    1 + (walk (((10^1512-1)/9)%M) 1512).2 + 16 ≤ 4*1512 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem numeric_1518 :
    1 + (walk (((10^1518-1)/9)%M) 1518).2 + 16 ≤ 4*1518 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem numeric_1524 :
    1 + (walk (((10^1524-1)/9)%M) 1524).2 + 16 ≤ 4*1524 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem numeric_1530 :
    1 + (walk (((10^1530-1)/9)%M) 1530).2 + 16 ≤ 4*1530 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem numeric_1536 :
    1 + (walk (((10^1536-1)/9)%M) 1536).2 + 16 ≤ 4*1536 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem numeric_1542 :
    1 + (walk (((10^1542-1)/9)%M) 1542).2 + 16 ≤ 4*1542 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem numeric_1548 :
    1 + (walk (((10^1548-1)/9)%M) 1548).2 + 16 ≤ 4*1548 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem numeric_1554 :
    1 + (walk (((10^1554-1)/9)%M) 1554).2 + 16 ≤ 4*1554 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem numeric_1560 :
    1 + (walk (((10^1560-1)/9)%M) 1560).2 + 16 ≤ 4*1560 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem numeric_1566 :
    1 + (walk (((10^1566-1)/9)%M) 1566).2 + 16 ≤ 4*1566 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem numeric_1572 :
    1 + (walk (((10^1572-1)/9)%M) 1572).2 + 16 ≤ 4*1572 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem numeric_1578 :
    1 + (walk (((10^1578-1)/9)%M) 1578).2 + 16 ≤ 4*1578 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem numeric_1584 :
    1 + (walk (((10^1584-1)/9)%M) 1584).2 + 16 ≤ 4*1584 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem numeric_1590 :
    1 + (walk (((10^1590-1)/9)%M) 1590).2 + 16 ≤ 4*1590 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem numeric_1596 :
    1 + (walk (((10^1596-1)/9)%M) 1596).2 + 16 ≤ 4*1596 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem numeric_1602 :
    1 + (walk (((10^1602-1)/9)%M) 1602).2 + 16 ≤ 4*1602 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem numeric_1608 :
    1 + (walk (((10^1608-1)/9)%M) 1608).2 + 16 ≤ 4*1608 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem numeric_1614 :
    1 + (walk (((10^1614-1)/9)%M) 1614).2 + 16 ≤ 4*1614 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem numeric_1620 :
    1 + (walk (((10^1620-1)/9)%M) 1620).2 + 16 ≤ 4*1620 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem numeric_1626 :
    1 + (walk (((10^1626-1)/9)%M) 1626).2 + 16 ≤ 4*1626 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem numeric_1632 :
    1 + (walk (((10^1632-1)/9)%M) 1632).2 + 16 ≤ 4*1632 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem numeric_1638 :
    1 + (walk (((10^1638-1)/9)%M) 1638).2 + 16 ≤ 4*1638 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem numeric_1644 :
    1 + (walk (((10^1644-1)/9)%M) 1644).2 + 16 ≤ 4*1644 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem numeric_1650 :
    1 + (walk (((10^1650-1)/9)%M) 1650).2 + 16 ≤ 4*1650 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem numeric_1656 :
    1 + (walk (((10^1656-1)/9)%M) 1656).2 + 16 ≤ 4*1656 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem numeric_1662 :
    1 + (walk (((10^1662-1)/9)%M) 1662).2 + 16 ≤ 4*1662 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem numeric_1668 :
    1 + (walk (((10^1668-1)/9)%M) 1668).2 + 16 ≤ 4*1668 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem numeric_1674 :
    1 + (walk (((10^1674-1)/9)%M) 1674).2 + 16 ≤ 4*1674 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem numeric_1680 :
    1 + (walk (((10^1680-1)/9)%M) 1680).2 + 16 ≤ 4*1680 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem numeric_1686 :
    1 + (walk (((10^1686-1)/9)%M) 1686).2 + 16 ≤ 4*1686 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem numeric_1692 :
    1 + (walk (((10^1692-1)/9)%M) 1692).2 + 16 ≤ 4*1692 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem numeric_1698 :
    1 + (walk (((10^1698-1)/9)%M) 1698).2 + 16 ≤ 4*1698 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem numeric_1704 :
    1 + (walk (((10^1704-1)/9)%M) 1704).2 + 16 ≤ 4*1704 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem numeric_1710 :
    1 + (walk (((10^1710-1)/9)%M) 1710).2 + 16 ≤ 4*1710 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem numeric_1716 :
    1 + (walk (((10^1716-1)/9)%M) 1716).2 + 16 ≤ 4*1716 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem numeric_1722 :
    1 + (walk (((10^1722-1)/9)%M) 1722).2 + 16 ≤ 4*1722 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem numeric_1728 :
    1 + (walk (((10^1728-1)/9)%M) 1728).2 + 16 ≤ 4*1728 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem numeric_1734 :
    1 + (walk (((10^1734-1)/9)%M) 1734).2 + 16 ≤ 4*1734 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem numeric_1740 :
    1 + (walk (((10^1740-1)/9)%M) 1740).2 + 16 ≤ 4*1740 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem numeric_1746 :
    1 + (walk (((10^1746-1)/9)%M) 1746).2 + 16 ≤ 4*1746 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem numeric_1752 :
    1 + (walk (((10^1752-1)/9)%M) 1752).2 + 16 ≤ 4*1752 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem numeric_1758 :
    1 + (walk (((10^1758-1)/9)%M) 1758).2 + 16 ≤ 4*1758 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem numeric_1764 :
    1 + (walk (((10^1764-1)/9)%M) 1764).2 + 16 ≤ 4*1764 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem numeric_1770 :
    1 + (walk (((10^1770-1)/9)%M) 1770).2 + 16 ≤ 4*1770 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem numeric_1776 :
    1 + (walk (((10^1776-1)/9)%M) 1776).2 + 16 ≤ 4*1776 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem numeric_1782 :
    1 + (walk (((10^1782-1)/9)%M) 1782).2 + 16 ≤ 4*1782 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem numeric_1788 :
    1 + (walk (((10^1788-1)/9)%M) 1788).2 + 16 ≤ 4*1788 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem numeric_1794 :
    1 + (walk (((10^1794-1)/9)%M) 1794).2 + 16 ≤ 4*1794 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem numeric_1800 :
    1 + (walk (((10^1800-1)/9)%M) 1800).2 + 16 ≤ 4*1800 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem numeric_1806 :
    1 + (walk (((10^1806-1)/9)%M) 1806).2 + 16 ≤ 4*1806 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem numeric_1812 :
    1 + (walk (((10^1812-1)/9)%M) 1812).2 + 16 ≤ 4*1812 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem numeric_1818 :
    1 + (walk (((10^1818-1)/9)%M) 1818).2 + 16 ≤ 4*1818 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem numeric_1824 :
    1 + (walk (((10^1824-1)/9)%M) 1824).2 + 16 ≤ 4*1824 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem numeric_1830 :
    1 + (walk (((10^1830-1)/9)%M) 1830).2 + 16 ≤ 4*1830 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem numeric_1836 :
    1 + (walk (((10^1836-1)/9)%M) 1836).2 + 16 ≤ 4*1836 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem numeric_1842 :
    1 + (walk (((10^1842-1)/9)%M) 1842).2 + 16 ≤ 4*1842 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem numeric_1848 :
    1 + (walk (((10^1848-1)/9)%M) 1848).2 + 16 ≤ 4*1848 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem numeric_1854 :
    1 + (walk (((10^1854-1)/9)%M) 1854).2 + 16 ≤ 4*1854 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem numeric_1860 :
    1 + (walk (((10^1860-1)/9)%M) 1860).2 + 16 ≤ 4*1860 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem numeric_1866 :
    1 + (walk (((10^1866-1)/9)%M) 1866).2 + 16 ≤ 4*1866 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem numeric_1872 :
    1 + (walk (((10^1872-1)/9)%M) 1872).2 + 16 ≤ 4*1872 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem numeric_1878 :
    1 + (walk (((10^1878-1)/9)%M) 1878).2 + 16 ≤ 4*1878 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem numeric_1884 :
    1 + (walk (((10^1884-1)/9)%M) 1884).2 + 16 ≤ 4*1884 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem numeric_1890 :
    1 + (walk (((10^1890-1)/9)%M) 1890).2 + 16 ≤ 4*1890 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem numeric_1896 :
    1 + (walk (((10^1896-1)/9)%M) 1896).2 + 16 ≤ 4*1896 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem numeric_1902 :
    1 + (walk (((10^1902-1)/9)%M) 1902).2 + 16 ≤ 4*1902 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem numeric_1908 :
    1 + (walk (((10^1908-1)/9)%M) 1908).2 + 16 ≤ 4*1908 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem numeric_1914 :
    1 + (walk (((10^1914-1)/9)%M) 1914).2 + 16 ≤ 4*1914 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem numeric_1920 :
    1 + (walk (((10^1920-1)/9)%M) 1920).2 + 16 ≤ 4*1920 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem numeric_1926 :
    1 + (walk (((10^1926-1)/9)%M) 1926).2 + 16 ≤ 4*1926 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem numeric_1932 :
    1 + (walk (((10^1932-1)/9)%M) 1932).2 + 16 ≤ 4*1932 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem numeric_1938 :
    1 + (walk (((10^1938-1)/9)%M) 1938).2 + 16 ≤ 4*1938 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem numeric_1944 :
    1 + (walk (((10^1944-1)/9)%M) 1944).2 + 16 ≤ 4*1944 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem numeric_1950 :
    1 + (walk (((10^1950-1)/9)%M) 1950).2 + 16 ≤ 4*1950 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem numeric_1956 :
    1 + (walk (((10^1956-1)/9)%M) 1956).2 + 16 ≤ 4*1956 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem numeric_1962 :
    1 + (walk (((10^1962-1)/9)%M) 1962).2 + 16 ≤ 4*1962 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem numeric_1968 :
    1 + (walk (((10^1968-1)/9)%M) 1968).2 + 16 ≤ 4*1968 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem numeric_1974 :
    1 + (walk (((10^1974-1)/9)%M) 1974).2 + 16 ≤ 4*1974 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem numeric_1980 :
    1 + (walk (((10^1980-1)/9)%M) 1980).2 + 16 ≤ 4*1980 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem numeric_1986 :
    1 + (walk (((10^1986-1)/9)%M) 1986).2 + 16 ≤ 4*1986 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem numeric_1992 :
    1 + (walk (((10^1992-1)/9)%M) 1992).2 + 16 ≤ 4*1992 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem numeric_1998 :
    1 + (walk (((10^1998-1)/9)%M) 1998).2 + 16 ≤ 4*1998 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem numeric_2004 :
    1 + (walk (((10^2004-1)/9)%M) 2004).2 + 16 ≤ 4*2004 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem numeric_2010 :
    1 + (walk (((10^2010-1)/9)%M) 2010).2 + 16 ≤ 4*2010 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem numeric_2016 :
    1 + (walk (((10^2016-1)/9)%M) 2016).2 + 16 ≤ 4*2016 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem numeric_2022 :
    1 + (walk (((10^2022-1)/9)%M) 2022).2 + 16 ≤ 4*2022 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem numeric_2028 :
    1 + (walk (((10^2028-1)/9)%M) 2028).2 + 16 ≤ 4*2028 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem numeric_2034 :
    1 + (walk (((10^2034-1)/9)%M) 2034).2 + 16 ≤ 4*2034 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem numeric_2040 :
    1 + (walk (((10^2040-1)/9)%M) 2040).2 + 16 ≤ 4*2040 := by decide +kernel

set_option maxHeartbeats 6000000 in
private theorem improved (n : ℕ) (hn : 1020 < n) (hn' : n ≤ 2040) (hdvd : 6 ∣ n) :
    a n + 16 ≤ 4*n := by
  apply le_trans (Nat.add_le_add_right (card_bound_ext n (by omega)) 16)
  rw [rep_closed]
  obtain ⟨k,rfl⟩ := hdvd
  have hkLo : 171 ≤ k := by omega
  have hkHi : k ≤ 340 := by omega
  interval_cases k
  · rw [show 6 * 171 = (1026:ℕ) by decide]
    exact numeric_1026
  · rw [show 6 * 172 = (1032:ℕ) by decide]
    exact numeric_1032
  · rw [show 6 * 173 = (1038:ℕ) by decide]
    exact numeric_1038
  · rw [show 6 * 174 = (1044:ℕ) by decide]
    exact numeric_1044
  · rw [show 6 * 175 = (1050:ℕ) by decide]
    exact numeric_1050
  · rw [show 6 * 176 = (1056:ℕ) by decide]
    exact numeric_1056
  · rw [show 6 * 177 = (1062:ℕ) by decide]
    exact numeric_1062
  · rw [show 6 * 178 = (1068:ℕ) by decide]
    exact numeric_1068
  · rw [show 6 * 179 = (1074:ℕ) by decide]
    exact numeric_1074
  · rw [show 6 * 180 = (1080:ℕ) by decide]
    exact numeric_1080
  · rw [show 6 * 181 = (1086:ℕ) by decide]
    exact numeric_1086
  · rw [show 6 * 182 = (1092:ℕ) by decide]
    exact numeric_1092
  · rw [show 6 * 183 = (1098:ℕ) by decide]
    exact numeric_1098
  · rw [show 6 * 184 = (1104:ℕ) by decide]
    exact numeric_1104
  · rw [show 6 * 185 = (1110:ℕ) by decide]
    exact numeric_1110
  · rw [show 6 * 186 = (1116:ℕ) by decide]
    exact numeric_1116
  · rw [show 6 * 187 = (1122:ℕ) by decide]
    exact numeric_1122
  · rw [show 6 * 188 = (1128:ℕ) by decide]
    exact numeric_1128
  · rw [show 6 * 189 = (1134:ℕ) by decide]
    exact numeric_1134
  · rw [show 6 * 190 = (1140:ℕ) by decide]
    exact numeric_1140
  · rw [show 6 * 191 = (1146:ℕ) by decide]
    exact numeric_1146
  · rw [show 6 * 192 = (1152:ℕ) by decide]
    exact numeric_1152
  · rw [show 6 * 193 = (1158:ℕ) by decide]
    exact numeric_1158
  · rw [show 6 * 194 = (1164:ℕ) by decide]
    exact numeric_1164
  · rw [show 6 * 195 = (1170:ℕ) by decide]
    exact numeric_1170
  · rw [show 6 * 196 = (1176:ℕ) by decide]
    exact numeric_1176
  · rw [show 6 * 197 = (1182:ℕ) by decide]
    exact numeric_1182
  · rw [show 6 * 198 = (1188:ℕ) by decide]
    exact numeric_1188
  · rw [show 6 * 199 = (1194:ℕ) by decide]
    exact numeric_1194
  · rw [show 6 * 200 = (1200:ℕ) by decide]
    exact numeric_1200
  · rw [show 6 * 201 = (1206:ℕ) by decide]
    exact numeric_1206
  · rw [show 6 * 202 = (1212:ℕ) by decide]
    exact numeric_1212
  · rw [show 6 * 203 = (1218:ℕ) by decide]
    exact numeric_1218
  · rw [show 6 * 204 = (1224:ℕ) by decide]
    exact numeric_1224
  · rw [show 6 * 205 = (1230:ℕ) by decide]
    exact numeric_1230
  · rw [show 6 * 206 = (1236:ℕ) by decide]
    exact numeric_1236
  · rw [show 6 * 207 = (1242:ℕ) by decide]
    exact numeric_1242
  · rw [show 6 * 208 = (1248:ℕ) by decide]
    exact numeric_1248
  · rw [show 6 * 209 = (1254:ℕ) by decide]
    exact numeric_1254
  · rw [show 6 * 210 = (1260:ℕ) by decide]
    exact numeric_1260
  · rw [show 6 * 211 = (1266:ℕ) by decide]
    exact numeric_1266
  · rw [show 6 * 212 = (1272:ℕ) by decide]
    exact numeric_1272
  · rw [show 6 * 213 = (1278:ℕ) by decide]
    exact numeric_1278
  · rw [show 6 * 214 = (1284:ℕ) by decide]
    exact numeric_1284
  · rw [show 6 * 215 = (1290:ℕ) by decide]
    exact numeric_1290
  · rw [show 6 * 216 = (1296:ℕ) by decide]
    exact numeric_1296
  · rw [show 6 * 217 = (1302:ℕ) by decide]
    exact numeric_1302
  · rw [show 6 * 218 = (1308:ℕ) by decide]
    exact numeric_1308
  · rw [show 6 * 219 = (1314:ℕ) by decide]
    exact numeric_1314
  · rw [show 6 * 220 = (1320:ℕ) by decide]
    exact numeric_1320
  · rw [show 6 * 221 = (1326:ℕ) by decide]
    exact numeric_1326
  · rw [show 6 * 222 = (1332:ℕ) by decide]
    exact numeric_1332
  · rw [show 6 * 223 = (1338:ℕ) by decide]
    exact numeric_1338
  · rw [show 6 * 224 = (1344:ℕ) by decide]
    exact numeric_1344
  · rw [show 6 * 225 = (1350:ℕ) by decide]
    exact numeric_1350
  · rw [show 6 * 226 = (1356:ℕ) by decide]
    exact numeric_1356
  · rw [show 6 * 227 = (1362:ℕ) by decide]
    exact numeric_1362
  · rw [show 6 * 228 = (1368:ℕ) by decide]
    exact numeric_1368
  · rw [show 6 * 229 = (1374:ℕ) by decide]
    exact numeric_1374
  · rw [show 6 * 230 = (1380:ℕ) by decide]
    exact numeric_1380
  · rw [show 6 * 231 = (1386:ℕ) by decide]
    exact numeric_1386
  · rw [show 6 * 232 = (1392:ℕ) by decide]
    exact numeric_1392
  · rw [show 6 * 233 = (1398:ℕ) by decide]
    exact numeric_1398
  · rw [show 6 * 234 = (1404:ℕ) by decide]
    exact numeric_1404
  · rw [show 6 * 235 = (1410:ℕ) by decide]
    exact numeric_1410
  · rw [show 6 * 236 = (1416:ℕ) by decide]
    exact numeric_1416
  · rw [show 6 * 237 = (1422:ℕ) by decide]
    exact numeric_1422
  · rw [show 6 * 238 = (1428:ℕ) by decide]
    exact numeric_1428
  · rw [show 6 * 239 = (1434:ℕ) by decide]
    exact numeric_1434
  · rw [show 6 * 240 = (1440:ℕ) by decide]
    exact numeric_1440
  · rw [show 6 * 241 = (1446:ℕ) by decide]
    exact numeric_1446
  · rw [show 6 * 242 = (1452:ℕ) by decide]
    exact numeric_1452
  · rw [show 6 * 243 = (1458:ℕ) by decide]
    exact numeric_1458
  · rw [show 6 * 244 = (1464:ℕ) by decide]
    exact numeric_1464
  · rw [show 6 * 245 = (1470:ℕ) by decide]
    exact numeric_1470
  · rw [show 6 * 246 = (1476:ℕ) by decide]
    exact numeric_1476
  · rw [show 6 * 247 = (1482:ℕ) by decide]
    exact numeric_1482
  · rw [show 6 * 248 = (1488:ℕ) by decide]
    exact numeric_1488
  · rw [show 6 * 249 = (1494:ℕ) by decide]
    exact numeric_1494
  · rw [show 6 * 250 = (1500:ℕ) by decide]
    exact numeric_1500
  · rw [show 6 * 251 = (1506:ℕ) by decide]
    exact numeric_1506
  · rw [show 6 * 252 = (1512:ℕ) by decide]
    exact numeric_1512
  · rw [show 6 * 253 = (1518:ℕ) by decide]
    exact numeric_1518
  · rw [show 6 * 254 = (1524:ℕ) by decide]
    exact numeric_1524
  · rw [show 6 * 255 = (1530:ℕ) by decide]
    exact numeric_1530
  · rw [show 6 * 256 = (1536:ℕ) by decide]
    exact numeric_1536
  · rw [show 6 * 257 = (1542:ℕ) by decide]
    exact numeric_1542
  · rw [show 6 * 258 = (1548:ℕ) by decide]
    exact numeric_1548
  · rw [show 6 * 259 = (1554:ℕ) by decide]
    exact numeric_1554
  · rw [show 6 * 260 = (1560:ℕ) by decide]
    exact numeric_1560
  · rw [show 6 * 261 = (1566:ℕ) by decide]
    exact numeric_1566
  · rw [show 6 * 262 = (1572:ℕ) by decide]
    exact numeric_1572
  · rw [show 6 * 263 = (1578:ℕ) by decide]
    exact numeric_1578
  · rw [show 6 * 264 = (1584:ℕ) by decide]
    exact numeric_1584
  · rw [show 6 * 265 = (1590:ℕ) by decide]
    exact numeric_1590
  · rw [show 6 * 266 = (1596:ℕ) by decide]
    exact numeric_1596
  · rw [show 6 * 267 = (1602:ℕ) by decide]
    exact numeric_1602
  · rw [show 6 * 268 = (1608:ℕ) by decide]
    exact numeric_1608
  · rw [show 6 * 269 = (1614:ℕ) by decide]
    exact numeric_1614
  · rw [show 6 * 270 = (1620:ℕ) by decide]
    exact numeric_1620
  · rw [show 6 * 271 = (1626:ℕ) by decide]
    exact numeric_1626
  · rw [show 6 * 272 = (1632:ℕ) by decide]
    exact numeric_1632
  · rw [show 6 * 273 = (1638:ℕ) by decide]
    exact numeric_1638
  · rw [show 6 * 274 = (1644:ℕ) by decide]
    exact numeric_1644
  · rw [show 6 * 275 = (1650:ℕ) by decide]
    exact numeric_1650
  · rw [show 6 * 276 = (1656:ℕ) by decide]
    exact numeric_1656
  · rw [show 6 * 277 = (1662:ℕ) by decide]
    exact numeric_1662
  · rw [show 6 * 278 = (1668:ℕ) by decide]
    exact numeric_1668
  · rw [show 6 * 279 = (1674:ℕ) by decide]
    exact numeric_1674
  · rw [show 6 * 280 = (1680:ℕ) by decide]
    exact numeric_1680
  · rw [show 6 * 281 = (1686:ℕ) by decide]
    exact numeric_1686
  · rw [show 6 * 282 = (1692:ℕ) by decide]
    exact numeric_1692
  · rw [show 6 * 283 = (1698:ℕ) by decide]
    exact numeric_1698
  · rw [show 6 * 284 = (1704:ℕ) by decide]
    exact numeric_1704
  · rw [show 6 * 285 = (1710:ℕ) by decide]
    exact numeric_1710
  · rw [show 6 * 286 = (1716:ℕ) by decide]
    exact numeric_1716
  · rw [show 6 * 287 = (1722:ℕ) by decide]
    exact numeric_1722
  · rw [show 6 * 288 = (1728:ℕ) by decide]
    exact numeric_1728
  · rw [show 6 * 289 = (1734:ℕ) by decide]
    exact numeric_1734
  · rw [show 6 * 290 = (1740:ℕ) by decide]
    exact numeric_1740
  · rw [show 6 * 291 = (1746:ℕ) by decide]
    exact numeric_1746
  · rw [show 6 * 292 = (1752:ℕ) by decide]
    exact numeric_1752
  · rw [show 6 * 293 = (1758:ℕ) by decide]
    exact numeric_1758
  · rw [show 6 * 294 = (1764:ℕ) by decide]
    exact numeric_1764
  · rw [show 6 * 295 = (1770:ℕ) by decide]
    exact numeric_1770
  · rw [show 6 * 296 = (1776:ℕ) by decide]
    exact numeric_1776
  · rw [show 6 * 297 = (1782:ℕ) by decide]
    exact numeric_1782
  · rw [show 6 * 298 = (1788:ℕ) by decide]
    exact numeric_1788
  · rw [show 6 * 299 = (1794:ℕ) by decide]
    exact numeric_1794
  · rw [show 6 * 300 = (1800:ℕ) by decide]
    exact numeric_1800
  · rw [show 6 * 301 = (1806:ℕ) by decide]
    exact numeric_1806
  · rw [show 6 * 302 = (1812:ℕ) by decide]
    exact numeric_1812
  · rw [show 6 * 303 = (1818:ℕ) by decide]
    exact numeric_1818
  · rw [show 6 * 304 = (1824:ℕ) by decide]
    exact numeric_1824
  · rw [show 6 * 305 = (1830:ℕ) by decide]
    exact numeric_1830
  · rw [show 6 * 306 = (1836:ℕ) by decide]
    exact numeric_1836
  · rw [show 6 * 307 = (1842:ℕ) by decide]
    exact numeric_1842
  · rw [show 6 * 308 = (1848:ℕ) by decide]
    exact numeric_1848
  · rw [show 6 * 309 = (1854:ℕ) by decide]
    exact numeric_1854
  · rw [show 6 * 310 = (1860:ℕ) by decide]
    exact numeric_1860
  · rw [show 6 * 311 = (1866:ℕ) by decide]
    exact numeric_1866
  · rw [show 6 * 312 = (1872:ℕ) by decide]
    exact numeric_1872
  · rw [show 6 * 313 = (1878:ℕ) by decide]
    exact numeric_1878
  · rw [show 6 * 314 = (1884:ℕ) by decide]
    exact numeric_1884
  · rw [show 6 * 315 = (1890:ℕ) by decide]
    exact numeric_1890
  · rw [show 6 * 316 = (1896:ℕ) by decide]
    exact numeric_1896
  · rw [show 6 * 317 = (1902:ℕ) by decide]
    exact numeric_1902
  · rw [show 6 * 318 = (1908:ℕ) by decide]
    exact numeric_1908
  · rw [show 6 * 319 = (1914:ℕ) by decide]
    exact numeric_1914
  · rw [show 6 * 320 = (1920:ℕ) by decide]
    exact numeric_1920
  · rw [show 6 * 321 = (1926:ℕ) by decide]
    exact numeric_1926
  · rw [show 6 * 322 = (1932:ℕ) by decide]
    exact numeric_1932
  · rw [show 6 * 323 = (1938:ℕ) by decide]
    exact numeric_1938
  · rw [show 6 * 324 = (1944:ℕ) by decide]
    exact numeric_1944
  · rw [show 6 * 325 = (1950:ℕ) by decide]
    exact numeric_1950
  · rw [show 6 * 326 = (1956:ℕ) by decide]
    exact numeric_1956
  · rw [show 6 * 327 = (1962:ℕ) by decide]
    exact numeric_1962
  · rw [show 6 * 328 = (1968:ℕ) by decide]
    exact numeric_1968
  · rw [show 6 * 329 = (1974:ℕ) by decide]
    exact numeric_1974
  · rw [show 6 * 330 = (1980:ℕ) by decide]
    exact numeric_1980
  · rw [show 6 * 331 = (1986:ℕ) by decide]
    exact numeric_1986
  · rw [show 6 * 332 = (1992:ℕ) by decide]
    exact numeric_1992
  · rw [show 6 * 333 = (1998:ℕ) by decide]
    exact numeric_1998
  · rw [show 6 * 334 = (2004:ℕ) by decide]
    exact numeric_2004
  · rw [show 6 * 335 = (2010:ℕ) by decide]
    exact numeric_2010
  · rw [show 6 * 336 = (2016:ℕ) by decide]
    exact numeric_2016
  · rw [show 6 * 337 = (2022:ℕ) by decide]
    exact numeric_2022
  · rw [show 6 * 338 = (2028:ℕ) by decide]
    exact numeric_2028
  · rw [show 6 * 339 = (2034:ℕ) by decide]
    exact numeric_2034
  · rw [show 6 * 340 = (2040:ℕ) by decide]
    exact numeric_2040

theorem OMA.solution : OMA.R_oeis_a265733_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n hn hu hd _
  exact (Nat.le_add_right _ 16).trans (improved n hn hu hd)
