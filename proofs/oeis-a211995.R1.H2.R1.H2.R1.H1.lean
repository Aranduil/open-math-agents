import OMAReductions.R_oeis_a211995_R1_H2_R1_H2_R1

namespace A211995Core

def scan (p q n : ℕ) : ℕ → Bool
  | 0 => true
  | k+1 => if 0 < (p >>> n) &&& (q-1) then scan (p * 7) (q * 2) (n+1) k else false

theorem scan_sound (k n : ℕ) (h : scan (7^n) (2^n) n k = true)
    (m : ℕ) (hm : n ≤ m) (hm' : m < n+k) : 0 < (7^m / 2^m) % 2^m := by
  induction k generalizing n with
  | zero => omega
  | succ k ih =>
    simp only [scan, Nat.shiftRight_eq_div_pow, Nat.and_two_pow_sub_one_eq_mod] at h
    split at h
    next hnow =>
      rcases eq_or_lt_of_le hm with rfl | hgt
      · exact hnow
      · exact ih (n+1) (by simpa only [pow_succ] using h) (by omega) (by omega)
    next => contradiction

open OMA.S_oeis_a211995

set_option maxRecDepth 20000 in
section
private theorem block_81 (n : ℕ) (hlo : 81 ≤ n) (hhi : n < 593) : 0 < a n := by
  exact scan_sound 512 81 (by decide +kernel) n hlo hhi

private theorem block_593 (n : ℕ) (hlo : 593 ≤ n) (hhi : n < 1105) : 0 < a n := by
  exact scan_sound 512 593 (by decide +kernel) n hlo hhi

private theorem block_1105 (n : ℕ) (hlo : 1105 ≤ n) (hhi : n < 1617) : 0 < a n := by
  exact scan_sound 512 1105 (by decide +kernel) n hlo hhi

private theorem block_1617 (n : ℕ) (hlo : 1617 ≤ n) (hhi : n < 2129) : 0 < a n := by
  exact scan_sound 512 1617 (by decide +kernel) n hlo hhi

private theorem block_2129 (n : ℕ) (hlo : 2129 ≤ n) (hhi : n < 2641) : 0 < a n := by
  exact scan_sound 512 2129 (by decide +kernel) n hlo hhi

private theorem block_2641 (n : ℕ) (hlo : 2641 ≤ n) (hhi : n < 3153) : 0 < a n := by
  exact scan_sound 512 2641 (by decide +kernel) n hlo hhi

private theorem block_3153 (n : ℕ) (hlo : 3153 ≤ n) (hhi : n < 3665) : 0 < a n := by
  exact scan_sound 512 3153 (by decide +kernel) n hlo hhi

private theorem block_3665 (n : ℕ) (hlo : 3665 ≤ n) (hhi : n < 4177) : 0 < a n := by
  exact scan_sound 512 3665 (by decide +kernel) n hlo hhi

private theorem block_4177 (n : ℕ) (hlo : 4177 ≤ n) (hhi : n < 4689) : 0 < a n := by
  exact scan_sound 512 4177 (by decide +kernel) n hlo hhi

private theorem block_4689 (n : ℕ) (hlo : 4689 ≤ n) (hhi : n < 5201) : 0 < a n := by
  exact scan_sound 512 4689 (by decide +kernel) n hlo hhi

private theorem block_5201 (n : ℕ) (hlo : 5201 ≤ n) (hhi : n < 5713) : 0 < a n := by
  exact scan_sound 512 5201 (by decide +kernel) n hlo hhi

private theorem block_5713 (n : ℕ) (hlo : 5713 ≤ n) (hhi : n < 6225) : 0 < a n := by
  exact scan_sound 512 5713 (by decide +kernel) n hlo hhi

private theorem block_6225 (n : ℕ) (hlo : 6225 ≤ n) (hhi : n < 6737) : 0 < a n := by
  exact scan_sound 512 6225 (by decide +kernel) n hlo hhi

private theorem block_6737 (n : ℕ) (hlo : 6737 ≤ n) (hhi : n < 7249) : 0 < a n := by
  exact scan_sound 512 6737 (by decide +kernel) n hlo hhi

private theorem block_7249 (n : ℕ) (hlo : 7249 ≤ n) (hhi : n < 7761) : 0 < a n := by
  exact scan_sound 512 7249 (by decide +kernel) n hlo hhi

private theorem block_7761 (n : ℕ) (hlo : 7761 ≤ n) (hhi : n < 8273) : 0 < a n := by
  exact scan_sound 512 7761 (by decide +kernel) n hlo hhi

private theorem block_8273 (n : ℕ) (hlo : 8273 ≤ n) (hhi : n < 8785) : 0 < a n := by
  exact scan_sound 512 8273 (by decide +kernel) n hlo hhi

private theorem block_8785 (n : ℕ) (hlo : 8785 ≤ n) (hhi : n < 9297) : 0 < a n := by
  exact scan_sound 512 8785 (by decide +kernel) n hlo hhi

private theorem block_9297 (n : ℕ) (hlo : 9297 ≤ n) (hhi : n < 9809) : 0 < a n := by
  exact scan_sound 512 9297 (by decide +kernel) n hlo hhi

private theorem block_9809 (n : ℕ) (hlo : 9809 ≤ n) (hhi : n < 10321) : 0 < a n := by
  exact scan_sound 512 9809 (by decide +kernel) n hlo hhi

private theorem block_10321 (n : ℕ) (hlo : 10321 ≤ n) (hhi : n < 10833) : 0 < a n := by
  exact scan_sound 512 10321 (by decide +kernel) n hlo hhi

private theorem block_10833 (n : ℕ) (hlo : 10833 ≤ n) (hhi : n < 11345) : 0 < a n := by
  exact scan_sound 512 10833 (by decide +kernel) n hlo hhi

private theorem block_11345 (n : ℕ) (hlo : 11345 ≤ n) (hhi : n < 11857) : 0 < a n := by
  exact scan_sound 512 11345 (by decide +kernel) n hlo hhi

private theorem block_11857 (n : ℕ) (hlo : 11857 ≤ n) (hhi : n < 12369) : 0 < a n := by
  exact scan_sound 512 11857 (by decide +kernel) n hlo hhi

private theorem block_12369 (n : ℕ) (hlo : 12369 ≤ n) (hhi : n < 12881) : 0 < a n := by
  exact scan_sound 512 12369 (by decide +kernel) n hlo hhi

private theorem block_12881 (n : ℕ) (hlo : 12881 ≤ n) (hhi : n < 13393) : 0 < a n := by
  exact scan_sound 512 12881 (by decide +kernel) n hlo hhi

private theorem block_13393 (n : ℕ) (hlo : 13393 ≤ n) (hhi : n < 13905) : 0 < a n := by
  exact scan_sound 512 13393 (by decide +kernel) n hlo hhi

private theorem block_13905 (n : ℕ) (hlo : 13905 ≤ n) (hhi : n < 14417) : 0 < a n := by
  exact scan_sound 512 13905 (by decide +kernel) n hlo hhi

private theorem block_14417 (n : ℕ) (hlo : 14417 ≤ n) (hhi : n < 14929) : 0 < a n := by
  exact scan_sound 512 14417 (by decide +kernel) n hlo hhi

private theorem block_14929 (n : ℕ) (hlo : 14929 ≤ n) (hhi : n < 15441) : 0 < a n := by
  exact scan_sound 512 14929 (by decide +kernel) n hlo hhi

private theorem block_15441 (n : ℕ) (hlo : 15441 ≤ n) (hhi : n < 15953) : 0 < a n := by
  exact scan_sound 512 15441 (by decide +kernel) n hlo hhi

private theorem block_15953 (n : ℕ) (hlo : 15953 ≤ n) (hhi : n < 16465) : 0 < a n := by
  exact scan_sound 512 15953 (by decide +kernel) n hlo hhi

private theorem block_16465 (n : ℕ) (hlo : 16465 ≤ n) (hhi : n < 16977) : 0 < a n := by
  exact scan_sound 512 16465 (by decide +kernel) n hlo hhi

private theorem block_16977 (n : ℕ) (hlo : 16977 ≤ n) (hhi : n < 17489) : 0 < a n := by
  exact scan_sound 512 16977 (by decide +kernel) n hlo hhi

private theorem block_17489 (n : ℕ) (hlo : 17489 ≤ n) (hhi : n < 18001) : 0 < a n := by
  exact scan_sound 512 17489 (by decide +kernel) n hlo hhi

private theorem block_18001 (n : ℕ) (hlo : 18001 ≤ n) (hhi : n < 18513) : 0 < a n := by
  exact scan_sound 512 18001 (by decide +kernel) n hlo hhi

private theorem block_18513 (n : ℕ) (hlo : 18513 ≤ n) (hhi : n < 19025) : 0 < a n := by
  exact scan_sound 512 18513 (by decide +kernel) n hlo hhi

private theorem block_19025 (n : ℕ) (hlo : 19025 ≤ n) (hhi : n < 19537) : 0 < a n := by
  exact scan_sound 512 19025 (by decide +kernel) n hlo hhi

private theorem block_19537 (n : ℕ) (hlo : 19537 ≤ n) (hhi : n < 20049) : 0 < a n := by
  exact scan_sound 512 19537 (by decide +kernel) n hlo hhi

private theorem block_20049 (n : ℕ) (hlo : 20049 ≤ n) (hhi : n < 20561) : 0 < a n := by
  exact scan_sound 512 20049 (by decide +kernel) n hlo hhi

private theorem block_20561 (n : ℕ) (hlo : 20561 ≤ n) (hhi : n < 21073) : 0 < a n := by
  exact scan_sound 512 20561 (by decide +kernel) n hlo hhi

private theorem block_21073 (n : ℕ) (hlo : 21073 ≤ n) (hhi : n < 21585) : 0 < a n := by
  exact scan_sound 512 21073 (by decide +kernel) n hlo hhi

private theorem block_21585 (n : ℕ) (hlo : 21585 ≤ n) (hhi : n < 22097) : 0 < a n := by
  exact scan_sound 512 21585 (by decide +kernel) n hlo hhi

private theorem block_22097 (n : ℕ) (hlo : 22097 ≤ n) (hhi : n < 22609) : 0 < a n := by
  exact scan_sound 512 22097 (by decide +kernel) n hlo hhi

private theorem block_22609 (n : ℕ) (hlo : 22609 ≤ n) (hhi : n < 23121) : 0 < a n := by
  exact scan_sound 512 22609 (by decide +kernel) n hlo hhi

private theorem block_23121 (n : ℕ) (hlo : 23121 ≤ n) (hhi : n < 23633) : 0 < a n := by
  exact scan_sound 512 23121 (by decide +kernel) n hlo hhi

private theorem block_23633 (n : ℕ) (hlo : 23633 ≤ n) (hhi : n < 24145) : 0 < a n := by
  exact scan_sound 512 23633 (by decide +kernel) n hlo hhi

private theorem block_24145 (n : ℕ) (hlo : 24145 ≤ n) (hhi : n < 24657) : 0 < a n := by
  exact scan_sound 512 24145 (by decide +kernel) n hlo hhi

private theorem block_24657 (n : ℕ) (hlo : 24657 ≤ n) (hhi : n < 25169) : 0 < a n := by
  exact scan_sound 512 24657 (by decide +kernel) n hlo hhi

private theorem block_25169 (n : ℕ) (hlo : 25169 ≤ n) (hhi : n < 25681) : 0 < a n := by
  exact scan_sound 512 25169 (by decide +kernel) n hlo hhi

private theorem block_25681 (n : ℕ) (hlo : 25681 ≤ n) (hhi : n < 26193) : 0 < a n := by
  exact scan_sound 512 25681 (by decide +kernel) n hlo hhi

private theorem block_26193 (n : ℕ) (hlo : 26193 ≤ n) (hhi : n < 26705) : 0 < a n := by
  exact scan_sound 512 26193 (by decide +kernel) n hlo hhi

private theorem block_26705 (n : ℕ) (hlo : 26705 ≤ n) (hhi : n < 27217) : 0 < a n := by
  exact scan_sound 512 26705 (by decide +kernel) n hlo hhi

private theorem block_27217 (n : ℕ) (hlo : 27217 ≤ n) (hhi : n < 27729) : 0 < a n := by
  exact scan_sound 512 27217 (by decide +kernel) n hlo hhi

private theorem block_27729 (n : ℕ) (hlo : 27729 ≤ n) (hhi : n < 28241) : 0 < a n := by
  exact scan_sound 512 27729 (by decide +kernel) n hlo hhi

private theorem block_28241 (n : ℕ) (hlo : 28241 ≤ n) (hhi : n < 28753) : 0 < a n := by
  exact scan_sound 512 28241 (by decide +kernel) n hlo hhi

private theorem block_28753 (n : ℕ) (hlo : 28753 ≤ n) (hhi : n < 29265) : 0 < a n := by
  exact scan_sound 512 28753 (by decide +kernel) n hlo hhi

private theorem block_29265 (n : ℕ) (hlo : 29265 ≤ n) (hhi : n < 29777) : 0 < a n := by
  exact scan_sound 512 29265 (by decide +kernel) n hlo hhi

private theorem block_29777 (n : ℕ) (hlo : 29777 ≤ n) (hhi : n < 30289) : 0 < a n := by
  exact scan_sound 512 29777 (by decide +kernel) n hlo hhi

private theorem block_30289 (n : ℕ) (hlo : 30289 ≤ n) (hhi : n < 30801) : 0 < a n := by
  exact scan_sound 512 30289 (by decide +kernel) n hlo hhi

private theorem block_30801 (n : ℕ) (hlo : 30801 ≤ n) (hhi : n < 31313) : 0 < a n := by
  exact scan_sound 512 30801 (by decide +kernel) n hlo hhi

private theorem block_31313 (n : ℕ) (hlo : 31313 ≤ n) (hhi : n < 31825) : 0 < a n := by
  exact scan_sound 512 31313 (by decide +kernel) n hlo hhi

private theorem block_31825 (n : ℕ) (hlo : 31825 ≤ n) (hhi : n < 32337) : 0 < a n := by
  exact scan_sound 512 31825 (by decide +kernel) n hlo hhi

private theorem block_32337 (n : ℕ) (hlo : 32337 ≤ n) (hhi : n < 32849) : 0 < a n := by
  exact scan_sound 512 32337 (by decide +kernel) n hlo hhi

private theorem block_32849 (n : ℕ) (hlo : 32849 ≤ n) (hhi : n < 33361) : 0 < a n := by
  exact scan_sound 512 32849 (by decide +kernel) n hlo hhi

private theorem block_33361 (n : ℕ) (hlo : 33361 ≤ n) (hhi : n < 33873) : 0 < a n := by
  exact scan_sound 512 33361 (by decide +kernel) n hlo hhi

private theorem block_33873 (n : ℕ) (hlo : 33873 ≤ n) (hhi : n < 34385) : 0 < a n := by
  exact scan_sound 512 33873 (by decide +kernel) n hlo hhi

private theorem block_34385 (n : ℕ) (hlo : 34385 ≤ n) (hhi : n < 34897) : 0 < a n := by
  exact scan_sound 512 34385 (by decide +kernel) n hlo hhi

private theorem block_34897 (n : ℕ) (hlo : 34897 ≤ n) (hhi : n < 35409) : 0 < a n := by
  exact scan_sound 512 34897 (by decide +kernel) n hlo hhi

private theorem block_35409 (n : ℕ) (hlo : 35409 ≤ n) (hhi : n < 35921) : 0 < a n := by
  exact scan_sound 512 35409 (by decide +kernel) n hlo hhi

private theorem block_35921 (n : ℕ) (hlo : 35921 ≤ n) (hhi : n < 36433) : 0 < a n := by
  exact scan_sound 512 35921 (by decide +kernel) n hlo hhi

private theorem block_36433 (n : ℕ) (hlo : 36433 ≤ n) (hhi : n < 36945) : 0 < a n := by
  exact scan_sound 512 36433 (by decide +kernel) n hlo hhi

private theorem block_36945 (n : ℕ) (hlo : 36945 ≤ n) (hhi : n < 37457) : 0 < a n := by
  exact scan_sound 512 36945 (by decide +kernel) n hlo hhi

private theorem block_37457 (n : ℕ) (hlo : 37457 ≤ n) (hhi : n < 37969) : 0 < a n := by
  exact scan_sound 512 37457 (by decide +kernel) n hlo hhi

private theorem block_37969 (n : ℕ) (hlo : 37969 ≤ n) (hhi : n < 38481) : 0 < a n := by
  exact scan_sound 512 37969 (by decide +kernel) n hlo hhi

private theorem block_38481 (n : ℕ) (hlo : 38481 ≤ n) (hhi : n < 38993) : 0 < a n := by
  exact scan_sound 512 38481 (by decide +kernel) n hlo hhi

private theorem block_38993 (n : ℕ) (hlo : 38993 ≤ n) (hhi : n < 39505) : 0 < a n := by
  exact scan_sound 512 38993 (by decide +kernel) n hlo hhi

private theorem block_39505 (n : ℕ) (hlo : 39505 ≤ n) (hhi : n < 40017) : 0 < a n := by
  exact scan_sound 512 39505 (by decide +kernel) n hlo hhi

private theorem block_40017 (n : ℕ) (hlo : 40017 ≤ n) (hhi : n < 40529) : 0 < a n := by
  exact scan_sound 512 40017 (by decide +kernel) n hlo hhi

private theorem block_40529 (n : ℕ) (hlo : 40529 ≤ n) (hhi : n < 41041) : 0 < a n := by
  exact scan_sound 512 40529 (by decide +kernel) n hlo hhi

private theorem block_41041 (n : ℕ) (hlo : 41041 ≤ n) (hhi : n < 41553) : 0 < a n := by
  exact scan_sound 512 41041 (by decide +kernel) n hlo hhi

private theorem block_41553 (n : ℕ) (hlo : 41553 ≤ n) (hhi : n < 42065) : 0 < a n := by
  exact scan_sound 512 41553 (by decide +kernel) n hlo hhi

private theorem block_42065 (n : ℕ) (hlo : 42065 ≤ n) (hhi : n < 42577) : 0 < a n := by
  exact scan_sound 512 42065 (by decide +kernel) n hlo hhi

private theorem block_42577 (n : ℕ) (hlo : 42577 ≤ n) (hhi : n < 43089) : 0 < a n := by
  exact scan_sound 512 42577 (by decide +kernel) n hlo hhi

private theorem block_43089 (n : ℕ) (hlo : 43089 ≤ n) (hhi : n < 43601) : 0 < a n := by
  exact scan_sound 512 43089 (by decide +kernel) n hlo hhi

private theorem block_43601 (n : ℕ) (hlo : 43601 ≤ n) (hhi : n < 44113) : 0 < a n := by
  exact scan_sound 512 43601 (by decide +kernel) n hlo hhi

private theorem block_44113 (n : ℕ) (hlo : 44113 ≤ n) (hhi : n < 44625) : 0 < a n := by
  exact scan_sound 512 44113 (by decide +kernel) n hlo hhi

private theorem block_44625 (n : ℕ) (hlo : 44625 ≤ n) (hhi : n < 45137) : 0 < a n := by
  exact scan_sound 512 44625 (by decide +kernel) n hlo hhi

private theorem block_45137 (n : ℕ) (hlo : 45137 ≤ n) (hhi : n < 45649) : 0 < a n := by
  exact scan_sound 512 45137 (by decide +kernel) n hlo hhi

private theorem block_45649 (n : ℕ) (hlo : 45649 ≤ n) (hhi : n < 46161) : 0 < a n := by
  exact scan_sound 512 45649 (by decide +kernel) n hlo hhi

private theorem block_46161 (n : ℕ) (hlo : 46161 ≤ n) (hhi : n < 46673) : 0 < a n := by
  exact scan_sound 512 46161 (by decide +kernel) n hlo hhi

private theorem block_46673 (n : ℕ) (hlo : 46673 ≤ n) (hhi : n < 47185) : 0 < a n := by
  exact scan_sound 512 46673 (by decide +kernel) n hlo hhi

private theorem block_47185 (n : ℕ) (hlo : 47185 ≤ n) (hhi : n < 47697) : 0 < a n := by
  exact scan_sound 512 47185 (by decide +kernel) n hlo hhi

private theorem block_47697 (n : ℕ) (hlo : 47697 ≤ n) (hhi : n < 48209) : 0 < a n := by
  exact scan_sound 512 47697 (by decide +kernel) n hlo hhi

private theorem block_48209 (n : ℕ) (hlo : 48209 ≤ n) (hhi : n < 48721) : 0 < a n := by
  exact scan_sound 512 48209 (by decide +kernel) n hlo hhi

private theorem block_48721 (n : ℕ) (hlo : 48721 ≤ n) (hhi : n < 49233) : 0 < a n := by
  exact scan_sound 512 48721 (by decide +kernel) n hlo hhi

private theorem block_49233 (n : ℕ) (hlo : 49233 ≤ n) (hhi : n < 49745) : 0 < a n := by
  exact scan_sound 512 49233 (by decide +kernel) n hlo hhi

private theorem block_49745 (n : ℕ) (hlo : 49745 ≤ n) (hhi : n < 50257) : 0 < a n := by
  exact scan_sound 512 49745 (by decide +kernel) n hlo hhi

private theorem block_50257 (n : ℕ) (hlo : 50257 ≤ n) (hhi : n < 50769) : 0 < a n := by
  exact scan_sound 512 50257 (by decide +kernel) n hlo hhi

private theorem block_50769 (n : ℕ) (hlo : 50769 ≤ n) (hhi : n < 51281) : 0 < a n := by
  exact scan_sound 512 50769 (by decide +kernel) n hlo hhi

private theorem block_51281 (n : ℕ) (hlo : 51281 ≤ n) (hhi : n < 51793) : 0 < a n := by
  exact scan_sound 512 51281 (by decide +kernel) n hlo hhi

private theorem block_51793 (n : ℕ) (hlo : 51793 ≤ n) (hhi : n < 52305) : 0 < a n := by
  exact scan_sound 512 51793 (by decide +kernel) n hlo hhi

private theorem block_52305 (n : ℕ) (hlo : 52305 ≤ n) (hhi : n < 52817) : 0 < a n := by
  exact scan_sound 512 52305 (by decide +kernel) n hlo hhi

private theorem block_52817 (n : ℕ) (hlo : 52817 ≤ n) (hhi : n < 53329) : 0 < a n := by
  exact scan_sound 512 52817 (by decide +kernel) n hlo hhi

private theorem block_53329 (n : ℕ) (hlo : 53329 ≤ n) (hhi : n < 53841) : 0 < a n := by
  exact scan_sound 512 53329 (by decide +kernel) n hlo hhi

private theorem block_53841 (n : ℕ) (hlo : 53841 ≤ n) (hhi : n < 54353) : 0 < a n := by
  exact scan_sound 512 53841 (by decide +kernel) n hlo hhi

private theorem block_54353 (n : ℕ) (hlo : 54353 ≤ n) (hhi : n < 54865) : 0 < a n := by
  exact scan_sound 512 54353 (by decide +kernel) n hlo hhi

private theorem block_54865 (n : ℕ) (hlo : 54865 ≤ n) (hhi : n < 55377) : 0 < a n := by
  exact scan_sound 512 54865 (by decide +kernel) n hlo hhi

private theorem block_55377 (n : ℕ) (hlo : 55377 ≤ n) (hhi : n < 55889) : 0 < a n := by
  exact scan_sound 512 55377 (by decide +kernel) n hlo hhi

private theorem block_55889 (n : ℕ) (hlo : 55889 ≤ n) (hhi : n < 56401) : 0 < a n := by
  exact scan_sound 512 55889 (by decide +kernel) n hlo hhi

private theorem block_56401 (n : ℕ) (hlo : 56401 ≤ n) (hhi : n < 56913) : 0 < a n := by
  exact scan_sound 512 56401 (by decide +kernel) n hlo hhi

private theorem block_56913 (n : ℕ) (hlo : 56913 ≤ n) (hhi : n < 57425) : 0 < a n := by
  exact scan_sound 512 56913 (by decide +kernel) n hlo hhi

private theorem block_57425 (n : ℕ) (hlo : 57425 ≤ n) (hhi : n < 57937) : 0 < a n := by
  exact scan_sound 512 57425 (by decide +kernel) n hlo hhi

private theorem block_57937 (n : ℕ) (hlo : 57937 ≤ n) (hhi : n < 58449) : 0 < a n := by
  exact scan_sound 512 57937 (by decide +kernel) n hlo hhi

private theorem block_58449 (n : ℕ) (hlo : 58449 ≤ n) (hhi : n < 58961) : 0 < a n := by
  exact scan_sound 512 58449 (by decide +kernel) n hlo hhi

private theorem block_58961 (n : ℕ) (hlo : 58961 ≤ n) (hhi : n < 59473) : 0 < a n := by
  exact scan_sound 512 58961 (by decide +kernel) n hlo hhi

private theorem block_59473 (n : ℕ) (hlo : 59473 ≤ n) (hhi : n < 59985) : 0 < a n := by
  exact scan_sound 512 59473 (by decide +kernel) n hlo hhi

private theorem block_59985 (n : ℕ) (hlo : 59985 ≤ n) (hhi : n < 60497) : 0 < a n := by
  exact scan_sound 512 59985 (by decide +kernel) n hlo hhi

private theorem block_60497 (n : ℕ) (hlo : 60497 ≤ n) (hhi : n < 61009) : 0 < a n := by
  exact scan_sound 512 60497 (by decide +kernel) n hlo hhi

private theorem block_61009 (n : ℕ) (hlo : 61009 ≤ n) (hhi : n < 61521) : 0 < a n := by
  exact scan_sound 512 61009 (by decide +kernel) n hlo hhi

private theorem block_61521 (n : ℕ) (hlo : 61521 ≤ n) (hhi : n < 62033) : 0 < a n := by
  exact scan_sound 512 61521 (by decide +kernel) n hlo hhi

private theorem block_62033 (n : ℕ) (hlo : 62033 ≤ n) (hhi : n < 62545) : 0 < a n := by
  exact scan_sound 512 62033 (by decide +kernel) n hlo hhi

private theorem block_62545 (n : ℕ) (hlo : 62545 ≤ n) (hhi : n < 63057) : 0 < a n := by
  exact scan_sound 512 62545 (by decide +kernel) n hlo hhi

private theorem block_63057 (n : ℕ) (hlo : 63057 ≤ n) (hhi : n < 63569) : 0 < a n := by
  exact scan_sound 512 63057 (by decide +kernel) n hlo hhi

private theorem block_63569 (n : ℕ) (hlo : 63569 ≤ n) (hhi : n < 64081) : 0 < a n := by
  exact scan_sound 512 63569 (by decide +kernel) n hlo hhi

private theorem block_64081 (n : ℕ) (hlo : 64081 ≤ n) (hhi : n < 64593) : 0 < a n := by
  exact scan_sound 512 64081 (by decide +kernel) n hlo hhi

private theorem block_64593 (n : ℕ) (hlo : 64593 ≤ n) (hhi : n < 65105) : 0 < a n := by
  exact scan_sound 512 64593 (by decide +kernel) n hlo hhi

private theorem block_65105 (n : ℕ) (hlo : 65105 ≤ n) (hhi : n < 65537) : 0 < a n := by
  exact scan_sound 432 65105 (by decide +kernel) n hlo hhi
end

private theorem certified (n : ℕ) (hn : 80 < n) (hcap : n ≤ 65536) : 0 < a n := by
  rcases Nat.lt_or_ge n 32849 with hl | hr
  · rcases Nat.lt_or_ge n 16465 with hl | hr
    · rcases Nat.lt_or_ge n 8273 with hl | hr
      · rcases Nat.lt_or_ge n 4177 with hl | hr
        · rcases Nat.lt_or_ge n 2129 with hl | hr
          · rcases Nat.lt_or_ge n 1105 with hl | hr
            · rcases Nat.lt_or_ge n 593 with hl | hr
              · exact block_81 n (by omega) (by omega)
              · exact block_593 n (by omega) (by omega)
            · rcases Nat.lt_or_ge n 1617 with hl | hr
              · exact block_1105 n (by omega) (by omega)
              · exact block_1617 n (by omega) (by omega)
          · rcases Nat.lt_or_ge n 3153 with hl | hr
            · rcases Nat.lt_or_ge n 2641 with hl | hr
              · exact block_2129 n (by omega) (by omega)
              · exact block_2641 n (by omega) (by omega)
            · rcases Nat.lt_or_ge n 3665 with hl | hr
              · exact block_3153 n (by omega) (by omega)
              · exact block_3665 n (by omega) (by omega)
        · rcases Nat.lt_or_ge n 6225 with hl | hr
          · rcases Nat.lt_or_ge n 5201 with hl | hr
            · rcases Nat.lt_or_ge n 4689 with hl | hr
              · exact block_4177 n (by omega) (by omega)
              · exact block_4689 n (by omega) (by omega)
            · rcases Nat.lt_or_ge n 5713 with hl | hr
              · exact block_5201 n (by omega) (by omega)
              · exact block_5713 n (by omega) (by omega)
          · rcases Nat.lt_or_ge n 7249 with hl | hr
            · rcases Nat.lt_or_ge n 6737 with hl | hr
              · exact block_6225 n (by omega) (by omega)
              · exact block_6737 n (by omega) (by omega)
            · rcases Nat.lt_or_ge n 7761 with hl | hr
              · exact block_7249 n (by omega) (by omega)
              · exact block_7761 n (by omega) (by omega)
      · rcases Nat.lt_or_ge n 12369 with hl | hr
        · rcases Nat.lt_or_ge n 10321 with hl | hr
          · rcases Nat.lt_or_ge n 9297 with hl | hr
            · rcases Nat.lt_or_ge n 8785 with hl | hr
              · exact block_8273 n (by omega) (by omega)
              · exact block_8785 n (by omega) (by omega)
            · rcases Nat.lt_or_ge n 9809 with hl | hr
              · exact block_9297 n (by omega) (by omega)
              · exact block_9809 n (by omega) (by omega)
          · rcases Nat.lt_or_ge n 11345 with hl | hr
            · rcases Nat.lt_or_ge n 10833 with hl | hr
              · exact block_10321 n (by omega) (by omega)
              · exact block_10833 n (by omega) (by omega)
            · rcases Nat.lt_or_ge n 11857 with hl | hr
              · exact block_11345 n (by omega) (by omega)
              · exact block_11857 n (by omega) (by omega)
        · rcases Nat.lt_or_ge n 14417 with hl | hr
          · rcases Nat.lt_or_ge n 13393 with hl | hr
            · rcases Nat.lt_or_ge n 12881 with hl | hr
              · exact block_12369 n (by omega) (by omega)
              · exact block_12881 n (by omega) (by omega)
            · rcases Nat.lt_or_ge n 13905 with hl | hr
              · exact block_13393 n (by omega) (by omega)
              · exact block_13905 n (by omega) (by omega)
          · rcases Nat.lt_or_ge n 15441 with hl | hr
            · rcases Nat.lt_or_ge n 14929 with hl | hr
              · exact block_14417 n (by omega) (by omega)
              · exact block_14929 n (by omega) (by omega)
            · rcases Nat.lt_or_ge n 15953 with hl | hr
              · exact block_15441 n (by omega) (by omega)
              · exact block_15953 n (by omega) (by omega)
    · rcases Nat.lt_or_ge n 24657 with hl | hr
      · rcases Nat.lt_or_ge n 20561 with hl | hr
        · rcases Nat.lt_or_ge n 18513 with hl | hr
          · rcases Nat.lt_or_ge n 17489 with hl | hr
            · rcases Nat.lt_or_ge n 16977 with hl | hr
              · exact block_16465 n (by omega) (by omega)
              · exact block_16977 n (by omega) (by omega)
            · rcases Nat.lt_or_ge n 18001 with hl | hr
              · exact block_17489 n (by omega) (by omega)
              · exact block_18001 n (by omega) (by omega)
          · rcases Nat.lt_or_ge n 19537 with hl | hr
            · rcases Nat.lt_or_ge n 19025 with hl | hr
              · exact block_18513 n (by omega) (by omega)
              · exact block_19025 n (by omega) (by omega)
            · rcases Nat.lt_or_ge n 20049 with hl | hr
              · exact block_19537 n (by omega) (by omega)
              · exact block_20049 n (by omega) (by omega)
        · rcases Nat.lt_or_ge n 22609 with hl | hr
          · rcases Nat.lt_or_ge n 21585 with hl | hr
            · rcases Nat.lt_or_ge n 21073 with hl | hr
              · exact block_20561 n (by omega) (by omega)
              · exact block_21073 n (by omega) (by omega)
            · rcases Nat.lt_or_ge n 22097 with hl | hr
              · exact block_21585 n (by omega) (by omega)
              · exact block_22097 n (by omega) (by omega)
          · rcases Nat.lt_or_ge n 23633 with hl | hr
            · rcases Nat.lt_or_ge n 23121 with hl | hr
              · exact block_22609 n (by omega) (by omega)
              · exact block_23121 n (by omega) (by omega)
            · rcases Nat.lt_or_ge n 24145 with hl | hr
              · exact block_23633 n (by omega) (by omega)
              · exact block_24145 n (by omega) (by omega)
      · rcases Nat.lt_or_ge n 28753 with hl | hr
        · rcases Nat.lt_or_ge n 26705 with hl | hr
          · rcases Nat.lt_or_ge n 25681 with hl | hr
            · rcases Nat.lt_or_ge n 25169 with hl | hr
              · exact block_24657 n (by omega) (by omega)
              · exact block_25169 n (by omega) (by omega)
            · rcases Nat.lt_or_ge n 26193 with hl | hr
              · exact block_25681 n (by omega) (by omega)
              · exact block_26193 n (by omega) (by omega)
          · rcases Nat.lt_or_ge n 27729 with hl | hr
            · rcases Nat.lt_or_ge n 27217 with hl | hr
              · exact block_26705 n (by omega) (by omega)
              · exact block_27217 n (by omega) (by omega)
            · rcases Nat.lt_or_ge n 28241 with hl | hr
              · exact block_27729 n (by omega) (by omega)
              · exact block_28241 n (by omega) (by omega)
        · rcases Nat.lt_or_ge n 30801 with hl | hr
          · rcases Nat.lt_or_ge n 29777 with hl | hr
            · rcases Nat.lt_or_ge n 29265 with hl | hr
              · exact block_28753 n (by omega) (by omega)
              · exact block_29265 n (by omega) (by omega)
            · rcases Nat.lt_or_ge n 30289 with hl | hr
              · exact block_29777 n (by omega) (by omega)
              · exact block_30289 n (by omega) (by omega)
          · rcases Nat.lt_or_ge n 31825 with hl | hr
            · rcases Nat.lt_or_ge n 31313 with hl | hr
              · exact block_30801 n (by omega) (by omega)
              · exact block_31313 n (by omega) (by omega)
            · rcases Nat.lt_or_ge n 32337 with hl | hr
              · exact block_31825 n (by omega) (by omega)
              · exact block_32337 n (by omega) (by omega)
  · rcases Nat.lt_or_ge n 49233 with hl | hr
    · rcases Nat.lt_or_ge n 41041 with hl | hr
      · rcases Nat.lt_or_ge n 36945 with hl | hr
        · rcases Nat.lt_or_ge n 34897 with hl | hr
          · rcases Nat.lt_or_ge n 33873 with hl | hr
            · rcases Nat.lt_or_ge n 33361 with hl | hr
              · exact block_32849 n (by omega) (by omega)
              · exact block_33361 n (by omega) (by omega)
            · rcases Nat.lt_or_ge n 34385 with hl | hr
              · exact block_33873 n (by omega) (by omega)
              · exact block_34385 n (by omega) (by omega)
          · rcases Nat.lt_or_ge n 35921 with hl | hr
            · rcases Nat.lt_or_ge n 35409 with hl | hr
              · exact block_34897 n (by omega) (by omega)
              · exact block_35409 n (by omega) (by omega)
            · rcases Nat.lt_or_ge n 36433 with hl | hr
              · exact block_35921 n (by omega) (by omega)
              · exact block_36433 n (by omega) (by omega)
        · rcases Nat.lt_or_ge n 38993 with hl | hr
          · rcases Nat.lt_or_ge n 37969 with hl | hr
            · rcases Nat.lt_or_ge n 37457 with hl | hr
              · exact block_36945 n (by omega) (by omega)
              · exact block_37457 n (by omega) (by omega)
            · rcases Nat.lt_or_ge n 38481 with hl | hr
              · exact block_37969 n (by omega) (by omega)
              · exact block_38481 n (by omega) (by omega)
          · rcases Nat.lt_or_ge n 40017 with hl | hr
            · rcases Nat.lt_or_ge n 39505 with hl | hr
              · exact block_38993 n (by omega) (by omega)
              · exact block_39505 n (by omega) (by omega)
            · rcases Nat.lt_or_ge n 40529 with hl | hr
              · exact block_40017 n (by omega) (by omega)
              · exact block_40529 n (by omega) (by omega)
      · rcases Nat.lt_or_ge n 45137 with hl | hr
        · rcases Nat.lt_or_ge n 43089 with hl | hr
          · rcases Nat.lt_or_ge n 42065 with hl | hr
            · rcases Nat.lt_or_ge n 41553 with hl | hr
              · exact block_41041 n (by omega) (by omega)
              · exact block_41553 n (by omega) (by omega)
            · rcases Nat.lt_or_ge n 42577 with hl | hr
              · exact block_42065 n (by omega) (by omega)
              · exact block_42577 n (by omega) (by omega)
          · rcases Nat.lt_or_ge n 44113 with hl | hr
            · rcases Nat.lt_or_ge n 43601 with hl | hr
              · exact block_43089 n (by omega) (by omega)
              · exact block_43601 n (by omega) (by omega)
            · rcases Nat.lt_or_ge n 44625 with hl | hr
              · exact block_44113 n (by omega) (by omega)
              · exact block_44625 n (by omega) (by omega)
        · rcases Nat.lt_or_ge n 47185 with hl | hr
          · rcases Nat.lt_or_ge n 46161 with hl | hr
            · rcases Nat.lt_or_ge n 45649 with hl | hr
              · exact block_45137 n (by omega) (by omega)
              · exact block_45649 n (by omega) (by omega)
            · rcases Nat.lt_or_ge n 46673 with hl | hr
              · exact block_46161 n (by omega) (by omega)
              · exact block_46673 n (by omega) (by omega)
          · rcases Nat.lt_or_ge n 48209 with hl | hr
            · rcases Nat.lt_or_ge n 47697 with hl | hr
              · exact block_47185 n (by omega) (by omega)
              · exact block_47697 n (by omega) (by omega)
            · rcases Nat.lt_or_ge n 48721 with hl | hr
              · exact block_48209 n (by omega) (by omega)
              · exact block_48721 n (by omega) (by omega)
    · rcases Nat.lt_or_ge n 57425 with hl | hr
      · rcases Nat.lt_or_ge n 53329 with hl | hr
        · rcases Nat.lt_or_ge n 51281 with hl | hr
          · rcases Nat.lt_or_ge n 50257 with hl | hr
            · rcases Nat.lt_or_ge n 49745 with hl | hr
              · exact block_49233 n (by omega) (by omega)
              · exact block_49745 n (by omega) (by omega)
            · rcases Nat.lt_or_ge n 50769 with hl | hr
              · exact block_50257 n (by omega) (by omega)
              · exact block_50769 n (by omega) (by omega)
          · rcases Nat.lt_or_ge n 52305 with hl | hr
            · rcases Nat.lt_or_ge n 51793 with hl | hr
              · exact block_51281 n (by omega) (by omega)
              · exact block_51793 n (by omega) (by omega)
            · rcases Nat.lt_or_ge n 52817 with hl | hr
              · exact block_52305 n (by omega) (by omega)
              · exact block_52817 n (by omega) (by omega)
        · rcases Nat.lt_or_ge n 55377 with hl | hr
          · rcases Nat.lt_or_ge n 54353 with hl | hr
            · rcases Nat.lt_or_ge n 53841 with hl | hr
              · exact block_53329 n (by omega) (by omega)
              · exact block_53841 n (by omega) (by omega)
            · rcases Nat.lt_or_ge n 54865 with hl | hr
              · exact block_54353 n (by omega) (by omega)
              · exact block_54865 n (by omega) (by omega)
          · rcases Nat.lt_or_ge n 56401 with hl | hr
            · rcases Nat.lt_or_ge n 55889 with hl | hr
              · exact block_55377 n (by omega) (by omega)
              · exact block_55889 n (by omega) (by omega)
            · rcases Nat.lt_or_ge n 56913 with hl | hr
              · exact block_56401 n (by omega) (by omega)
              · exact block_56913 n (by omega) (by omega)
      · rcases Nat.lt_or_ge n 61521 with hl | hr
        · rcases Nat.lt_or_ge n 59473 with hl | hr
          · rcases Nat.lt_or_ge n 58449 with hl | hr
            · rcases Nat.lt_or_ge n 57937 with hl | hr
              · exact block_57425 n (by omega) (by omega)
              · exact block_57937 n (by omega) (by omega)
            · rcases Nat.lt_or_ge n 58961 with hl | hr
              · exact block_58449 n (by omega) (by omega)
              · exact block_58961 n (by omega) (by omega)
          · rcases Nat.lt_or_ge n 60497 with hl | hr
            · rcases Nat.lt_or_ge n 59985 with hl | hr
              · exact block_59473 n (by omega) (by omega)
              · exact block_59985 n (by omega) (by omega)
            · rcases Nat.lt_or_ge n 61009 with hl | hr
              · exact block_60497 n (by omega) (by omega)
              · exact block_61009 n (by omega) (by omega)
        · rcases Nat.lt_or_ge n 63569 with hl | hr
          · rcases Nat.lt_or_ge n 62545 with hl | hr
            · rcases Nat.lt_or_ge n 62033 with hl | hr
              · exact block_61521 n (by omega) (by omega)
              · exact block_62033 n (by omega) (by omega)
            · rcases Nat.lt_or_ge n 63057 with hl | hr
              · exact block_62545 n (by omega) (by omega)
              · exact block_63057 n (by omega) (by omega)
          · rcases Nat.lt_or_ge n 64593 with hl | hr
            · rcases Nat.lt_or_ge n 64081 with hl | hr
              · exact block_63569 n (by omega) (by omega)
              · exact block_64081 n (by omega) (by omega)
            · rcases Nat.lt_or_ge n 65105 with hl | hr
              · exact block_64593 n (by omega) (by omega)
              · exact block_65105 n (by omega) (by omega)

end A211995Core

theorem OMA.solution : OMA.R_oeis_a211995_R1_H2_R1_H2_R1.H1 := A211995Core.certified
