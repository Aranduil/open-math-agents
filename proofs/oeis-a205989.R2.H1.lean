import OMAReductions.R_oeis_a205989_R2
import Mathlib

-- Credit: Justin Dehorty (@jdehorty), Number Rosette.
-- Original formalization by Sudharsan Rajendiran.
-- https://doi.org/10.5281/zenodo.24490947

-- Earlier decimal work by @ddanila and @AgenticEdge-CA.

section
/-!
Pratt trees and the full order of a prescribed label.

Based on the method of RosetteFormalization/Lucas, with the exponent
read in groups of four bits and repeated factors compressed.
-/
namespace RosetteOrder

/-- Exponent read in radix 16. The bound is checked in the certificate. -/
def walk (n b : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1
  | h+1, t => ((walk n b h (t/16))^16 * b^(t%16)) % n

lemma walk_spec (n b h t : ℕ) (ht : t < 16^h) :
    (walk n b h t : ZMod n) = (b : ZMod n)^t := by
  induction h generalizing t with
  | zero =>
    simp only [pow_zero] at ht
    have he : t = 0 := by omega
    simp [he, walk]
  | succ h ih =>
    have hv : t/16 < 16^h := by
      rw [pow_succ] at ht
      omega
    rw [walk, ZMod.natCast_mod, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, ih _ hv,
        ← pow_mul, ← pow_add, show t/16*16+t%16=t by omega]

/-- Support and multiplicities are separate. -/
def vol (xs : List (ℕ × ℕ)) : ℕ :=
  (xs.map fun x => x.1^x.2).prod

lemma in_support {n q : ℕ} {xs : List (ℕ × ℕ)}
    (hq : q.Prime) (hc : ∀ x ∈ xs, Nat.Prime x.1)
    (hn : vol xs = n) (hd : q ∣ n) : ∃ x ∈ xs, x.1 = q := by
  rw [← hn, vol] at hd
  obtain ⟨r, hr, hqr⟩ := (Prime.dvd_prod_iff hq.prime).1 hd
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hr
  exact ⟨x, hx, (Nat.prime_dvd_prime_iff_eq hq (hc x hx) |>.mp
    (hq.dvd_of_dvd_pow hqr)).symm⟩

def traceOK (n b h : ℕ) (xs : List (ℕ × ℕ)) : Bool :=
  1 < n && n-1 < 16^h && vol xs == n-1 &&
    walk n b h (n-1) == 1 &&
    xs.all fun x => walk n b h ((n-1)/x.1) != 1

def Full (n b : ℕ) : Prop := n.Prime ∧ orderOf (b : ZMod n) = n-1

theorem complete (n b h : ℕ) (xs : List (ℕ × ℕ))
    (hc : ∀ x ∈ xs, Nat.Prime x.1) (ok : traceOK n b h xs = true) :
    Full n b := by
  simp only [traceOK, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true,
    bne_iff_ne] at ok
  obtain ⟨⟨⟨⟨hn,hl⟩,hv⟩,hw⟩,hes⟩ := ok
  have whole : (b : ZMod n)^(n-1) = 1 := by
    rw [← walk_spec n b h _ hl,hw,Nat.cast_one]
  have proper : ∀ q : ℕ, q.Prime → q ∣ n-1 → (b : ZMod n)^((n-1)/q) ≠ 1 := by
    intro q hq hd hr
    obtain ⟨x,hx,rfl⟩ := in_support hq hc hv hd
    have hl' := (Nat.div_le_self (n-1) x.1).trans_lt hl
    rw [← walk_spec n b h _ hl'] at hr
    apply hes x hx
    rw [← Nat.cast_one (R := ZMod n),ZMod.natCast_eq_natCast_iff'] at hr
    have hh : 0 < h := by
      by_contra! h0
      rw [Nat.eq_zero_of_le_zero h0, pow_zero] at hl
      omega
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hh.ne'
    rw [walk,Nat.mod_mod,Nat.mod_eq_of_lt hn] at hr
    exact hr
  exact ⟨lucas_primality n _ whole proper,
    orderOf_eq_of_pow_and_pow_div_prime (Nat.sub_pos_of_lt hn) whole proper⟩
end RosetteOrder

namespace RosetteOrder
def ProperList (xs : List (ℕ × ℕ)) : Prop := ∀ x ∈ xs, Nat.Prime x.1
theorem stop : ProperList [] := by simp [ProperList]
theorem branch {p : ℕ} (h : Nat.Prime p) (e : ℕ) {xs : List (ℕ × ℕ)}
    (tail : ProperList xs) : ProperList ((p,e)::xs) := by
  intro x hx
  rcases List.mem_cons.mp hx with rfl | h'
  · exact h
  · exact tail _ h'

def cover (P : ℕ → Prop) (a b : ℕ) : Prop := ∀ d : ℕ, a ≤ d → d ≤ b → P d
theorem chain {P : ℕ → Prop} {a b c : ℕ}
    (u : cover P a b) (v : cover P (b+1) c) : cover P a c := by
  intro d hd h
  by_cases hb : d ≤ b
  · exact u d hd hb
  · exact v d (by omega) h


def Decimal (d : ℕ) : Prop := ∃ p : ℕ, Full p 10 ∧ 10^d < p ∧ 2*p < 3*10^d

/-- An expansion of the predecessor represents the candidate exactly.
    Its support controls both the primality test and the orbit test. -/
def cert (n h : ℕ) (xs : List (ℕ × ℕ)) : Bool :=
  let p := vol xs + 1
  decide (10^n < p) && decide (2*p < 3*10^n) && traceOK p 10 h xs

theorem fromTree (n h : ℕ) (xs : List (ℕ × ℕ))
    (hc : ProperList xs) (ok : cert n h xs = true) : cover Decimal n n := by
  simp only [cert,Bool.and_eq_true,decide_eq_true_eq] at ok
  intro m lo hi
  obtain rfl : n = m := le_antisymm lo hi
  exact ⟨_, complete _ 10 h xs hc ok.2, ok.1⟩

end RosetteOrder
namespace DecimalCertificates
open RosetteOrder

private theorem p2 : Nat.Prime 2 := by norm_num
private theorem p3 : Nat.Prime 3 := by norm_num
private theorem p5 : Nat.Prime 5 := by norm_num
private theorem p7 : Nat.Prime 7 := by norm_num
private theorem p11 : Nat.Prime 11 := by norm_num
private theorem p13 : Nat.Prime 13 := by norm_num
private theorem p17 : Nat.Prime 17 := by norm_num
private theorem p19 : Nat.Prime 19 := by norm_num
private theorem p23 : Nat.Prime 23 := by norm_num
private theorem p29 : Nat.Prime 29 := by norm_num
private theorem p31 : Nat.Prime 31 := by norm_num
private theorem p37 : Nat.Prime 37 := by norm_num
private theorem p41 : Nat.Prime 41 := by norm_num
private theorem p43 : Nat.Prime 43 := by norm_num
private theorem p47 : Nat.Prime 47 := by norm_num
private theorem p53 : Nat.Prime 53 := by norm_num
private theorem p59 : Nat.Prime 59 := by norm_num
private theorem p61 : Nat.Prime 61 := by norm_num
private theorem p67 : Nat.Prime 67 := by norm_num
private theorem p71 : Nat.Prime 71 := by norm_num
private theorem p73 : Nat.Prime 73 := by norm_num
private theorem p79 : Nat.Prime 79 := by norm_num
private theorem p83 : Nat.Prime 83 := by norm_num
private theorem p89 : Nat.Prime 89 := by norm_num
private theorem p97 : Nat.Prime 97 := by norm_num
private theorem p101 : Nat.Prime 101 := by norm_num
private theorem p103 : Nat.Prime 103 := by norm_num
private theorem p107 : Nat.Prime 107 := by norm_num
private theorem p109 : Nat.Prime 109 := by norm_num
private theorem p113 : Nat.Prime 113 := by norm_num
private theorem p127 : Nat.Prime 127 := by norm_num
private theorem p131 : Nat.Prime 131 := by norm_num
private theorem p137 : Nat.Prime 137 := by norm_num
private theorem p139 : Nat.Prime 139 := by norm_num
private theorem p149 : Nat.Prime 149 := by norm_num
private theorem p151 : Nat.Prime 151 := by norm_num
private theorem p157 : Nat.Prime 157 := by norm_num
private theorem p163 : Nat.Prime 163 := by norm_num
private theorem p167 : Nat.Prime 167 := by norm_num
private theorem p173 : Nat.Prime 173 := by norm_num
private theorem p179 : Nat.Prime 179 := by norm_num
private theorem p181 : Nat.Prime 181 := by norm_num
private theorem p191 : Nat.Prime 191 := by norm_num
private theorem p193 : Nat.Prime 193 := by norm_num
private theorem p197 : Nat.Prime 197 := by norm_num
private theorem p199 : Nat.Prime 199 := by norm_num
private theorem p211 : Nat.Prime 211 := by norm_num
private theorem p223 : Nat.Prime 223 := by norm_num
private theorem p229 : Nat.Prime 229 := by norm_num
private theorem p233 : Nat.Prime 233 := by norm_num
private theorem p239 : Nat.Prime 239 := by norm_num
private theorem p241 : Nat.Prime 241 := by norm_num
private theorem p251 : Nat.Prime 251 := by norm_num
private theorem p257 : Nat.Prime 257 := (complete 257 3 3 _ (branch p2 8 stop) (by decide +kernel)).1
private theorem p271 : Nat.Prime 271 := (complete 271 6 3 _ (branch p2 1 (branch p3 3 (branch p5 1 stop))) (by decide +kernel)).1
private theorem p277 : Nat.Prime 277 := (complete 277 5 3 _ (branch p2 2 (branch p3 1 (branch p23 1 stop))) (by decide +kernel)).1
private theorem p281 : Nat.Prime 281 := (complete 281 3 3 _ (branch p2 3 (branch p5 1 (branch p7 1 stop))) (by decide +kernel)).1
private theorem p283 : Nat.Prime 283 := (complete 283 3 3 _ (branch p2 1 (branch p3 1 (branch p47 1 stop))) (by decide +kernel)).1
private theorem p293 : Nat.Prime 293 := (complete 293 2 3 _ (branch p2 2 (branch p73 1 stop)) (by decide +kernel)).1
private theorem p307 : Nat.Prime 307 := (complete 307 5 3 _ (branch p2 1 (branch p3 2 (branch p17 1 stop))) (by decide +kernel)).1
private theorem p311 : Nat.Prime 311 := (complete 311 17 3 _ (branch p2 1 (branch p5 1 (branch p31 1 stop))) (by decide +kernel)).1
private theorem p313 : Nat.Prime 313 := (complete 313 10 3 _ (branch p2 3 (branch p3 1 (branch p13 1 stop))) (by decide +kernel)).1
private theorem p317 : Nat.Prime 317 := (complete 317 2 3 _ (branch p2 2 (branch p79 1 stop)) (by decide +kernel)).1
private theorem p331 : Nat.Prime 331 := (complete 331 3 3 _ (branch p2 1 (branch p3 1 (branch p5 1 (branch p11 1 stop)))) (by decide +kernel)).1
private theorem p337 : Nat.Prime 337 := (complete 337 10 3 _ (branch p2 4 (branch p3 1 (branch p7 1 stop))) (by decide +kernel)).1
private theorem p359 : Nat.Prime 359 := (complete 359 7 3 _ (branch p2 1 (branch p179 1 stop)) (by decide +kernel)).1
private theorem p373 : Nat.Prime 373 := (complete 373 2 3 _ (branch p2 2 (branch p3 1 (branch p31 1 stop))) (by decide +kernel)).1
private theorem p379 : Nat.Prime 379 := (complete 379 2 3 _ (branch p2 1 (branch p3 3 (branch p7 1 stop))) (by decide +kernel)).1
private theorem p419 : Nat.Prime 419 := (complete 419 2 3 _ (branch p2 1 (branch p11 1 (branch p19 1 stop))) (by decide +kernel)).1
private theorem p431 : Nat.Prime 431 := (complete 431 7 3 _ (branch p2 1 (branch p5 1 (branch p43 1 stop))) (by decide +kernel)).1
private theorem p443 : Nat.Prime 443 := (complete 443 2 3 _ (branch p2 1 (branch p13 1 (branch p17 1 stop))) (by decide +kernel)).1
private theorem p463 : Nat.Prime 463 := (complete 463 3 3 _ (branch p2 1 (branch p3 1 (branch p7 1 (branch p11 1 stop)))) (by decide +kernel)).1
private theorem p479 : Nat.Prime 479 := (complete 479 13 3 _ (branch p2 1 (branch p239 1 stop)) (by decide +kernel)).1
private theorem p491 : Nat.Prime 491 := (complete 491 2 3 _ (branch p2 1 (branch p5 1 (branch p7 2 stop))) (by decide +kernel)).1
private theorem p503 : Nat.Prime 503 := (complete 503 5 3 _ (branch p2 1 (branch p251 1 stop)) (by decide +kernel)).1
private theorem p509 : Nat.Prime 509 := (complete 509 2 3 _ (branch p2 2 (branch p127 1 stop)) (by decide +kernel)).1
private theorem p523 : Nat.Prime 523 := (complete 523 2 3 _ (branch p2 1 (branch p3 2 (branch p29 1 stop))) (by decide +kernel)).1
private theorem p569 : Nat.Prime 569 := (complete 569 3 3 _ (branch p2 3 (branch p71 1 stop)) (by decide +kernel)).1
private theorem p593 : Nat.Prime 593 := (complete 593 3 3 _ (branch p2 4 (branch p37 1 stop)) (by decide +kernel)).1
private theorem p599 : Nat.Prime 599 := (complete 599 7 3 _ (branch p2 1 (branch p13 1 (branch p23 1 stop))) (by decide +kernel)).1
private theorem p619 : Nat.Prime 619 := (complete 619 2 3 _ (branch p2 1 (branch p3 1 (branch p103 1 stop))) (by decide +kernel)).1
private theorem p643 : Nat.Prime 643 := (complete 643 11 3 _ (branch p2 1 (branch p3 1 (branch p107 1 stop))) (by decide +kernel)).1
private theorem p691 : Nat.Prime 691 := (complete 691 3 3 _ (branch p2 1 (branch p3 1 (branch p5 1 (branch p23 1 stop)))) (by decide +kernel)).1
private theorem p719 : Nat.Prime 719 := (complete 719 11 3 _ (branch p2 1 (branch p359 1 stop)) (by decide +kernel)).1
private theorem p739 : Nat.Prime 739 := (complete 739 3 3 _ (branch p2 1 (branch p3 2 (branch p41 1 stop))) (by decide +kernel)).1
private theorem p751 : Nat.Prime 751 := (complete 751 3 3 _ (branch p2 1 (branch p3 1 (branch p5 3 stop))) (by decide +kernel)).1
private theorem p761 : Nat.Prime 761 := (complete 761 6 3 _ (branch p2 3 (branch p5 1 (branch p19 1 stop))) (by decide +kernel)).1
private theorem p829 : Nat.Prime 829 := (complete 829 2 3 _ (branch p2 2 (branch p3 2 (branch p23 1 stop))) (by decide +kernel)).1
private theorem p839 : Nat.Prime 839 := (complete 839 11 3 _ (branch p2 1 (branch p419 1 stop)) (by decide +kernel)).1
private theorem p853 : Nat.Prime 853 := (complete 853 2 3 _ (branch p2 2 (branch p3 1 (branch p71 1 stop))) (by decide +kernel)).1
private theorem p907 : Nat.Prime 907 := (complete 907 2 3 _ (branch p2 1 (branch p3 1 (branch p151 1 stop))) (by decide +kernel)).1
private theorem p997 : Nat.Prime 997 := (complete 997 7 3 _ (branch p2 2 (branch p3 1 (branch p83 1 stop))) (by decide +kernel)).1
private theorem p1013 : Nat.Prime 1013 := (complete 1013 3 3 _ (branch p2 2 (branch p11 1 (branch p23 1 stop))) (by decide +kernel)).1
private theorem p1019 : Nat.Prime 1019 := (complete 1019 2 3 _ (branch p2 1 (branch p509 1 stop)) (by decide +kernel)).1
private theorem p1021 : Nat.Prime 1021 := (complete 1021 10 3 _ (branch p2 2 (branch p3 1 (branch p5 1 (branch p17 1 stop)))) (by decide +kernel)).1
private theorem p1031 : Nat.Prime 1031 := (complete 1031 14 3 _ (branch p2 1 (branch p5 1 (branch p103 1 stop))) (by decide +kernel)).1
private theorem p1033 : Nat.Prime 1033 := (complete 1033 5 3 _ (branch p2 3 (branch p3 1 (branch p43 1 stop))) (by decide +kernel)).1
private theorem p1049 : Nat.Prime 1049 := (complete 1049 3 3 _ (branch p2 3 (branch p131 1 stop)) (by decide +kernel)).1
private theorem p1063 : Nat.Prime 1063 := (complete 1063 3 3 _ (branch p2 1 (branch p3 2 (branch p59 1 stop))) (by decide +kernel)).1
private theorem p1087 : Nat.Prime 1087 := (complete 1087 3 3 _ (branch p2 1 (branch p3 1 (branch p181 1 stop))) (by decide +kernel)).1
private theorem p1091 : Nat.Prime 1091 := (complete 1091 2 3 _ (branch p2 1 (branch p5 1 (branch p109 1 stop))) (by decide +kernel)).1
private theorem p1103 : Nat.Prime 1103 := (complete 1103 5 3 _ (branch p2 1 (branch p19 1 (branch p29 1 stop))) (by decide +kernel)).1
private theorem p1301 : Nat.Prime 1301 := (complete 1301 2 3 _ (branch p2 2 (branch p5 2 (branch p13 1 stop))) (by decide +kernel)).1
private theorem p1423 : Nat.Prime 1423 := (complete 1423 3 3 _ (branch p2 1 (branch p3 2 (branch p79 1 stop))) (by decide +kernel)).1
private theorem p1481 : Nat.Prime 1481 := (complete 1481 3 3 _ (branch p2 3 (branch p5 1 (branch p37 1 stop))) (by decide +kernel)).1
private theorem p1931 : Nat.Prime 1931 := (complete 1931 2 3 _ (branch p2 1 (branch p5 1 (branch p193 1 stop))) (by decide +kernel)).1
private theorem p2129 : Nat.Prime 2129 := (complete 2129 3 3 _ (branch p2 4 (branch p7 1 (branch p19 1 stop))) (by decide +kernel)).1
private theorem p2207 : Nat.Prime 2207 := (complete 2207 5 3 _ (branch p2 1 (branch p1103 1 stop)) (by decide +kernel)).1
private theorem p2339 : Nat.Prime 2339 := (complete 2339 2 3 _ (branch p2 1 (branch p7 1 (branch p167 1 stop))) (by decide +kernel)).1
private theorem p2621 : Nat.Prime 2621 := (complete 2621 2 3 _ (branch p2 2 (branch p5 1 (branch p131 1 stop))) (by decide +kernel)).1
private theorem p2749 : Nat.Prime 2749 := (complete 2749 6 3 _ (branch p2 2 (branch p3 1 (branch p229 1 stop))) (by decide +kernel)).1
private theorem p2953 : Nat.Prime 2953 := (complete 2953 13 3 _ (branch p2 3 (branch p3 2 (branch p41 1 stop))) (by decide +kernel)).1
private theorem p2963 : Nat.Prime 2963 := (complete 2963 2 3 _ (branch p2 1 (branch p1481 1 stop)) (by decide +kernel)).1
private theorem p2971 : Nat.Prime 2971 := (complete 2971 10 3 _ (branch p2 1 (branch p3 3 (branch p5 1 (branch p11 1 stop)))) (by decide +kernel)).1
private theorem p3181 : Nat.Prime 3181 := (complete 3181 7 3 _ (branch p2 2 (branch p3 1 (branch p5 1 (branch p53 1 stop)))) (by decide +kernel)).1
private theorem p3323 : Nat.Prime 3323 := (complete 3323 2 3 _ (branch p2 1 (branch p11 1 (branch p151 1 stop))) (by decide +kernel)).1
private theorem p3361 : Nat.Prime 3361 := (complete 3361 22 3 _ (branch p2 5 (branch p3 1 (branch p5 1 (branch p7 1 stop)))) (by decide +kernel)).1
private theorem p3449 : Nat.Prime 3449 := (complete 3449 3 3 _ (branch p2 3 (branch p431 1 stop)) (by decide +kernel)).1
private theorem p4441 : Nat.Prime 4441 := (complete 4441 21 4 _ (branch p2 3 (branch p3 1 (branch p5 1 (branch p37 1 stop)))) (by decide +kernel)).1
private theorem p6977 : Nat.Prime 6977 := (complete 6977 3 4 _ (branch p2 6 (branch p109 1 stop)) (by decide +kernel)).1
private theorem p68239 : Nat.Prime 68239 := (complete 68239 3 5 _ (branch p2 1 (branch p3 2 (branch p17 1 (branch p223 1 stop)))) (by decide +kernel)).1

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private theorem chunk2 : cover Decimal 2 17 := by
  have p1163 : Nat.Prime 1163 := (complete 1163 5 3 _ (branch p2 1 (branch p7 1 (branch p83 1 stop))) (by decide +kernel)).1
  have p2381 : Nat.Prime 2381 := (complete 2381 3 3 _ (branch p2 2 (branch p5 1 (branch p7 1 (branch p17 1 stop)))) (by decide +kernel)).1
  have p3881 : Nat.Prime 3881 := (complete 3881 13 3 _ (branch p2 3 (branch p5 1 (branch p97 1 stop))) (by decide +kernel)).1
  have p4967 : Nat.Prime 4967 := (complete 4967 5 4 _ (branch p2 1 (branch p13 1 (branch p191 1 stop))) (by decide +kernel)).1
  have p5003 : Nat.Prime 5003 := (complete 5003 2 4 _ (branch p2 1 (branch p41 1 (branch p61 1 stop))) (by decide +kernel)).1
  have p5333 : Nat.Prime 5333 := (complete 5333 2 4 _ (branch p2 2 (branch p31 1 (branch p43 1 stop))) (by decide +kernel)).1
  have p6029 : Nat.Prime 6029 := (complete 6029 2 4 _ (branch p2 2 (branch p11 1 (branch p137 1 stop))) (by decide +kernel)).1
  have p7411 : Nat.Prime 7411 := (complete 7411 2 4 _ (branch p2 1 (branch p3 1 (branch p5 1 (branch p13 1 (branch p19 1 stop))))) (by decide +kernel)).1
  have p10667 : Nat.Prime 10667 := (complete 10667 2 4 _ (branch p2 1 (branch p5333 1 stop)) (by decide +kernel)).1
  have p11113 : Nat.Prime 11113 := (complete 11113 13 4 _ (branch p2 3 (branch p3 1 (branch p463 1 stop))) (by decide +kernel)).1
  have p29803 : Nat.Prime 29803 := (complete 29803 7 4 _ (branch p2 1 (branch p3 1 (branch p4967 1 stop))) (by decide +kernel)).1
  have p136547 : Nat.Prime 136547 := (complete 136547 2 5 _ (branch p2 1 (branch p67 1 (branch p1019 1 stop))) (by decide +kernel)).1
  have p256033 : Nat.Prime 256033 := (complete 256033 10 5 _ (branch p2 5 (branch p3 2 (branch p7 1 (branch p127 1 stop)))) (by decide +kernel)).1
  have p400009 : Nat.Prime 400009 := (complete 400009 19 5 _ (branch p2 3 (branch p3 1 (branch p7 1 (branch p2381 1 stop)))) (by decide +kernel)).1
  have w2 : cover Decimal 2 2 :=
    fromTree 2 2 _ (branch p2 2 (branch p3 3 stop)) (by decide +kernel)
  have w3 : cover Decimal 3 3 :=
    fromTree 3 3 _ (branch p2 1 (branch p509 1 stop)) (by decide +kernel)
  have w4 : cover Decimal 4 4 :=
    fromTree 4 4 _ (branch p2 1 (branch p5003 1 stop)) (by decide +kernel)
  have w5 : cover Decimal 5 5 :=
    fromTree 5 5 _ (branch p2 1 (branch p43 1 (branch p1163 1 stop))) (by decide +kernel)
  have w6 : cover Decimal 6 6 :=
    fromTree 6 5 _ (branch p2 1 (branch p3 2 (branch p5 1 (branch p11113 1 stop)))) (by decide +kernel)
  have w7 : cover Decimal 7 7 :=
    fromTree 7 6 _ (branch p2 1 (branch p3 3 (branch p5 2 (branch p7411 1 stop)))) (by decide +kernel)
  have w8 : cover Decimal 8 8 :=
    fromTree 8 7 _ (branch p2 1 (branch p5 3 (branch p400009 1 stop))) (by decide +kernel)
  have w9 : cover Decimal 9 9 :=
    fromTree 9 8 _ (branch p2 1 (branch p3 1 (branch p5 6 (branch p10667 1 stop)))) (by decide +kernel)
  have w10 : cover Decimal 10 10 :=
    fromTree 10 9 _ (branch p2 1 (branch p3 1 (branch p5 6 (branch p107 1 (branch p997 1 stop))))) (by decide +kernel)
  have w11 : cover Decimal 11 11 :=
    fromTree 11 10 _ (branch p2 1 (branch p3 1 (branch p5 8 (branch p11 1 (branch p3881 1 stop))))) (by decide +kernel)
  have w12 : cover Decimal 12 12 :=
    fromTree 12 10 _ (branch p2 1 (branch p5 9 (branch p256033 1 stop))) (by decide +kernel)
  have w13 : cover Decimal 13 13 :=
    fromTree 13 11 _ (branch p2 1 (branch p5 11 (branch p17 1 (branch p6029 1 stop)))) (by decide +kernel)
  have w14 : cover Decimal 14 14 :=
    fromTree 14 12 _ (branch p2 1 (branch p3 6 (branch p5 12 (branch p281 1 stop)))) (by decide +kernel)
  have w15 : cover Decimal 15 15 :=
    fromTree 15 13 _ (branch p2 1 (branch p3 1 (branch p5 13 (branch p136547 1 stop)))) (by decide +kernel)
  have w16 : cover Decimal 16 16 :=
    fromTree 16 14 _ (branch p2 1 (branch p5 15 (branch p7 1 (branch p11 1 (branch p2129 1 stop))))) (by decide +kernel)
  have w17 : cover Decimal 17 17 :=
    fromTree 17 15 _ (branch p2 1 (branch p5 16 (branch p11 1 (branch p29803 1 stop)))) (by decide +kernel)
  exact (chain (chain (chain (chain w2 w3) (chain w4 w5)) (chain (chain w6 w7) (chain w8 w9))) (chain (chain (chain w10 w11) (chain w12 w13)) (chain (chain w14 w15) (chain w16 w17))))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private theorem chunk18 : cover Decimal 18 33 := by
  have p607 : Nat.Prime 607 := (complete 607 3 3 _ (branch p2 1 (branch p3 1 (branch p101 1 stop))) (by decide +kernel)).1
  have p683 : Nat.Prime 683 := (complete 683 5 3 _ (branch p2 1 (branch p11 1 (branch p31 1 stop))) (by decide +kernel)).1
  have p743 : Nat.Prime 743 := (complete 743 5 3 _ (branch p2 1 (branch p7 1 (branch p53 1 stop))) (by decide +kernel)).1
  have p2179 : Nat.Prime 2179 := (complete 2179 7 3 _ (branch p2 1 (branch p3 2 (branch p11 2 stop))) (by decide +kernel)).1
  have p6823 : Nat.Prime 6823 := (complete 6823 3 4 _ (branch p2 1 (branch p3 2 (branch p379 1 stop))) (by decide +kernel)).1
  have p47939 : Nat.Prime 47939 := (complete 47939 2 4 _ (branch p2 1 (branch p11 1 (branch p2179 1 stop))) (by decide +kernel)).1
  have p55927 : Nat.Prime 55927 := (complete 55927 3 4 _ (branch p2 1 (branch p3 2 (branch p13 1 (branch p239 1 stop)))) (by decide +kernel)).1
  have p131129 : Nat.Prime 131129 := (complete 131129 3 5 _ (branch p2 3 (branch p37 1 (branch p443 1 stop))) (by decide +kernel)).1
  have p209717 : Nat.Prime 209717 := (complete 209717 2 5 _ (branch p2 2 (branch p13 1 (branch p37 1 (branch p109 1 stop)))) (by decide +kernel)).1
  have w18 : cover Decimal 18 18 :=
    fromTree 18 15 _ (branch p2 1 (branch p5 18 (branch p131129 1 stop))) (by decide +kernel)
  have w19 : cover Decimal 19 19 :=
    fromTree 19 16 _ (branch p2 1 (branch p3 5 (branch p5 19 (branch p13 1 (branch p83 1 stop))))) (by decide +kernel)
  have w20 : cover Decimal 20 20 :=
    fromTree 20 17 _ (branch p2 1 (branch p3 2 (branch p5 21 (branch p43 1 (branch p271 1 stop))))) (by decide +kernel)
  have w21 : cover Decimal 21 21 :=
    fromTree 21 18 _ (branch p2 1 (branch p5 22 (branch p209717 1 stop))) (by decide +kernel)
  have w22 : cover Decimal 22 22 :=
    fromTree 22 19 _ (branch p2 1 (branch p5 23 (branch p607 1 (branch p691 1 stop)))) (by decide +kernel)
  have w23 : cover Decimal 23 23 :=
    fromTree 23 20 _ (branch p2 1 (branch p3 1 (branch p5 25 (branch p55927 1 stop)))) (by decide +kernel)
  have w24 : cover Decimal 24 24 :=
    fromTree 24 20 _ (branch p2 1 (branch p5 26 (branch p7 1 (branch p47939 1 stop)))) (by decide +kernel)
  have w25 : cover Decimal 25 25 :=
    fromTree 25 21 _ (branch p2 1 (branch p5 28 (branch p11 1 (branch p37 1 (branch p331 1 stop))))) (by decide +kernel)
  have w26 : cover Decimal 26 26 :=
    fromTree 26 22 _ (branch p2 1 (branch p3 1 (branch p5 29 (branch p37 1 (branch p41 1 (branch p59 1 stop)))))) (by decide +kernel)
  have w27 : cover Decimal 27 27 :=
    fromTree 27 23 _ (branch p2 1 (branch p5 31 (branch p41 1 (branch p2621 1 stop)))) (by decide +kernel)
  have w28 : cover Decimal 28 28 :=
    fromTree 28 24 _ (branch p2 1 (branch p3 2 (branch p5 33 (branch p7 1 (branch p683 1 stop))))) (by decide +kernel)
  have w29 : cover Decimal 29 29 :=
    fromTree 29 25 _ (branch p2 1 (branch p3 2 (branch p5 33 (branch p7 1 (branch p6823 1 stop))))) (by decide +kernel)
  have w30 : cover Decimal 30 30 :=
    fromTree 30 25 _ (branch p2 1 (branch p5 35 (branch p239 1 (branch p719 1 stop)))) (by decide +kernel)
  have w31 : cover Decimal 31 31 :=
    fromTree 31 26 _ (branch p2 1 (branch p5 36 (branch p463 1 (branch p743 1 stop)))) (by decide +kernel)
  have w32 : cover Decimal 32 32 :=
    fromTree 32 27 _ (branch p2 1 (branch p3 2 (branch p5 38 (branch p41 1 (branch p373 1 stop))))) (by decide +kernel)
  have w33 : cover Decimal 33 33 :=
    fromTree 33 28 _ (branch p2 1 (branch p5 40 (branch p7 1 (branch p29 1 (branch p271 1 stop))))) (by decide +kernel)
  exact (chain (chain (chain (chain w18 w19) (chain w20 w21)) (chain (chain w22 w23) (chain w24 w25))) (chain (chain (chain w26 w27) (chain w28 w29)) (chain (chain w30 w31) (chain w32 w33))))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private theorem chunk34 : cover Decimal 34 49 := by
  have p433 : Nat.Prime 433 := (complete 433 5 3 _ (branch p2 4 (branch p3 3 stop)) (by decide +kernel)).1
  have p613 : Nat.Prime 613 := (complete 613 2 3 _ (branch p2 2 (branch p3 2 (branch p17 1 stop))) (by decide +kernel)).1
  have p1531 : Nat.Prime 1531 := (complete 1531 2 3 _ (branch p2 1 (branch p3 2 (branch p5 1 (branch p17 1 stop)))) (by decide +kernel)).1
  have p1567 : Nat.Prime 1567 := (complete 1567 3 3 _ (branch p2 1 (branch p3 3 (branch p29 1 stop))) (by decide +kernel)).1
  have p1657 : Nat.Prime 1657 := (complete 1657 11 3 _ (branch p2 3 (branch p3 2 (branch p23 1 stop))) (by decide +kernel)).1
  have p1733 : Nat.Prime 1733 := (complete 1733 2 3 _ (branch p2 2 (branch p433 1 stop)) (by decide +kernel)).1
  have p2267 : Nat.Prime 2267 := (complete 2267 2 3 _ (branch p2 1 (branch p11 1 (branch p103 1 stop))) (by decide +kernel)).1
  have p2729 : Nat.Prime 2729 := (complete 2729 3 3 _ (branch p2 3 (branch p11 1 (branch p31 1 stop))) (by decide +kernel)).1
  have p6131 : Nat.Prime 6131 := (complete 6131 2 4 _ (branch p2 1 (branch p5 1 (branch p613 1 stop))) (by decide +kernel)).1
  have p13729 : Nat.Prime 13729 := (complete 13729 23 4 _ (branch p2 5 (branch p3 1 (branch p11 1 (branch p13 1 stop)))) (by decide +kernel)).1
  have p15013 : Nat.Prime 15013 := (complete 15013 2 4 _ (branch p2 2 (branch p3 3 (branch p139 1 stop))) (by decide +kernel)).1
  have p36787 : Nat.Prime 36787 := (complete 36787 2 4 _ (branch p2 1 (branch p3 1 (branch p6131 1 stop))) (by decide +kernel)).1
  have p48869 : Nat.Prime 48869 := (complete 48869 2 4 _ (branch p2 2 (branch p19 1 (branch p643 1 stop))) (by decide +kernel)).1
  have p93827 : Nat.Prime 93827 := (complete 93827 2 5 _ (branch p2 1 (branch p43 1 (branch p1091 1 stop))) (by decide +kernel)).1
  have p150131 : Nat.Prime 150131 := (complete 150131 2 5 _ (branch p2 1 (branch p5 1 (branch p15013 1 stop))) (by decide +kernel)).1
  have p225353 : Nat.Prime 225353 := (complete 225353 3 5 _ (branch p2 3 (branch p17 1 (branch p1657 1 stop))) (by decide +kernel)).1
  have w34 : cover Decimal 34 34 :=
    fromTree 34 29 _ (branch p2 1 (branch p3 1 (branch p5 41 (branch p36787 1 stop)))) (by decide +kernel)
  have w35 : cover Decimal 35 35 :=
    fromTree 35 30 _ (branch p2 1 (branch p5 43 (branch p7 1 (branch p61 1 (branch p103 1 stop))))) (by decide +kernel)
  have w36 : cover Decimal 36 36 :=
    fromTree 36 30 _ (branch p2 1 (branch p3 2 (branch p5 43 (branch p48869 1 stop)))) (by decide +kernel)
  have w37 : cover Decimal 37 37 :=
    fromTree 37 31 _ (branch p2 1 (branch p5 46 (branch p23 1 (branch p1531 1 stop)))) (by decide +kernel)
  have w38 : cover Decimal 38 38 :=
    fromTree 38 32 _ (branch p2 1 (branch p3 1 (branch p5 46 (branch p43 1 (branch p2729 1 stop))))) (by decide +kernel)
  have w39 : cover Decimal 39 39 :=
    fromTree 39 33 _ (branch p2 1 (branch p5 49 (branch p157 1 (branch p181 1 stop)))) (by decide +kernel)
  have w40 : cover Decimal 40 40 :=
    fromTree 40 34 _ (branch p2 1 (branch p3 1 (branch p5 49 (branch p93827 1 stop)))) (by decide +kernel)
  have w41 : cover Decimal 41 41 :=
    fromTree 41 35 _ (branch p2 1 (branch p5 52 (branch p13 1 (branch p1733 1 stop)))) (by decide +kernel)
  have w42 : cover Decimal 42 42 :=
    fromTree 42 35 _ (branch p2 1 (branch p5 52 (branch p225353 1 stop))) (by decide +kernel)
  have w43 : cover Decimal 43 43 :=
    fromTree 43 36 _ (branch p2 1 (branch p3 1 (branch p5 53 (branch p150131 1 stop)))) (by decide +kernel)
  have w44 : cover Decimal 44 44 :=
    fromTree 44 37 _ (branch p2 1 (branch p5 56 (branch p23 1 (branch p1567 1 stop)))) (by decide +kernel)
  have w45 : cover Decimal 45 45 :=
    fromTree 45 38 _ (branch p2 1 (branch p3 1 (branch p5 56 (branch p53 1 (branch p2267 1 stop))))) (by decide +kernel)
  have w46 : cover Decimal 46 46 :=
    fromTree 46 39 _ (branch p2 1 (branch p3 1 (branch p5 58 (branch p53 1 (branch p907 1 stop))))) (by decide +kernel)
  have w47 : cover Decimal 47 47 :=
    fromTree 47 40 _ (branch p2 1 (branch p3 1 (branch p5 59 (branch p7 1 (branch p13729 1 stop))))) (by decide +kernel)
  have w48 : cover Decimal 48 48 :=
    fromTree 48 40 _ (branch p2 1 (branch p5 61 (branch p29 1 (branch p41 1 (branch p97 1 stop))))) (by decide +kernel)
  have w49 : cover Decimal 49 49 :=
    fromTree 49 41 _ (branch p2 1 (branch p5 63 (branch p107 1 (branch p431 1 stop)))) (by decide +kernel)
  exact (chain (chain (chain (chain w34 w35) (chain w36 w37)) (chain (chain w38 w39) (chain w40 w41))) (chain (chain (chain w42 w43) (chain w44 w45)) (chain (chain w46 w47) (chain w48 w49))))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private theorem chunk50 : cover Decimal 50 65 := by
  have p421 : Nat.Prime 421 := (complete 421 2 3 _ (branch p2 2 (branch p3 1 (branch p5 1 (branch p7 1 stop)))) (by decide +kernel)).1
  have p1601 : Nat.Prime 1601 := (complete 1601 3 3 _ (branch p2 6 (branch p5 2 stop)) (by decide +kernel)).1
  have p1979 : Nat.Prime 1979 := (complete 1979 2 3 _ (branch p2 1 (branch p23 1 (branch p43 1 stop))) (by decide +kernel)).1
  have p2687 : Nat.Prime 2687 := (complete 2687 5 3 _ (branch p2 1 (branch p17 1 (branch p79 1 stop))) (by decide +kernel)).1
  have p3203 : Nat.Prime 3203 := (complete 3203 2 3 _ (branch p2 1 (branch p1601 1 stop)) (by decide +kernel)).1
  have p6037 : Nat.Prime 6037 := (complete 6037 5 4 _ (branch p2 2 (branch p3 1 (branch p503 1 stop))) (by decide +kernel)).1
  have p19709 : Nat.Prime 19709 := (complete 19709 2 4 _ (branch p2 2 (branch p13 1 (branch p379 1 stop))) (by decide +kernel)).1
  have p20173 : Nat.Prime 20173 := (complete 20173 2 4 _ (branch p2 2 (branch p3 1 (branch p41 2 stop))) (by decide +kernel)).1
  have p30313 : Nat.Prime 30313 := (complete 30313 5 4 _ (branch p2 3 (branch p3 2 (branch p421 1 stop))) (by decide +kernel)).1
  have p39419 : Nat.Prime 39419 := (complete 39419 2 4 _ (branch p2 1 (branch p19709 1 stop)) (by decide +kernel)).1
  have p302329 : Nat.Prime 302329 := (complete 302329 7 5 _ (branch p2 3 (branch p3 2 (branch p13 1 (branch p17 1 (branch p19 1 stop))))) (by decide +kernel)).1
  have p461917 : Nat.Prime 461917 := (complete 461917 2 5 _ (branch p2 2 (branch p3 3 (branch p7 1 (branch p13 1 (branch p47 1 stop))))) (by decide +kernel)).1
  have p484153 : Nat.Prime 484153 := (complete 484153 5 5 _ (branch p2 3 (branch p3 1 (branch p20173 1 stop))) (by decide +kernel)).1
  have w50 : cover Decimal 50 50 :=
    fromTree 50 42 _ (branch p2 1 (branch p5 63 (branch p461917 1 stop))) (by decide +kernel)
  have w51 : cover Decimal 51 51 :=
    fromTree 51 43 _ (branch p2 1 (branch p3 1 (branch p5 65 (branch p7 1 (branch p11 1 (branch p17 1 (branch p47 1 stop))))))) (by decide +kernel)
  have w52 : cover Decimal 52 52 :=
    fromTree 52 44 _ (branch p2 1 (branch p5 66 (branch p11 1 (branch p17 1 (branch p1979 1 stop))))) (by decide +kernel)
  have w53 : cover Decimal 53 53 :=
    fromTree 53 45 _ (branch p2 1 (branch p5 69 (branch p11 1 (branch p2687 1 stop)))) (by decide +kernel)
  have w54 : cover Decimal 54 54 :=
    fromTree 54 45 _ (branch p2 1 (branch p5 69 (branch p7 2 (branch p6037 1 stop)))) (by decide +kernel)
  have w55 : cover Decimal 55 55 :=
    fromTree 55 46 _ (branch p2 1 (branch p3 1 (branch p5 71 (branch p39419 1 stop)))) (by decide +kernel)
  have w56 : cover Decimal 56 56 :=
    fromTree 56 47 _ (branch p2 1 (branch p5 73 (branch p11 1 (branch p59 1 (branch p73 1 stop))))) (by decide +kernel)
  have w57 : cover Decimal 57 57 :=
    fromTree 57 48 _ (branch p2 1 (branch p5 73 (branch p7 1 (branch p109 1 (branch p619 1 stop))))) (by decide +kernel)
  have w58 : cover Decimal 58 58 :=
    fromTree 58 49 _ (branch p2 1 (branch p5 75 (branch p59 1 (branch p3203 1 stop)))) (by decide +kernel)
  have w59 : cover Decimal 59 59 :=
    fromTree 59 49 _ (branch p2 1 (branch p3 2 (branch p5 76 (branch p199 1 (branch p211 1 stop))))) (by decide +kernel)
  have w60 : cover Decimal 60 60 :=
    fromTree 60 50 _ (branch p2 1 (branch p5 79 (branch p30313 1 stop))) (by decide +kernel)
  have w61 : cover Decimal 61 61 :=
    fromTree 61 51 _ (branch p2 1 (branch p5 79 (branch p302329 1 stop))) (by decide +kernel)
  have w62 : cover Decimal 62 62 :=
    fromTree 62 52 _ (branch p2 1 (branch p3 1 (branch p5 82 (branch p11 2 (branch p67 1 stop))))) (by decide +kernel)
  have w63 : cover Decimal 63 63 :=
    fromTree 63 53 _ (branch p2 1 (branch p3 1 (branch p5 82 (branch p37 2 (branch p59 1 stop))))) (by decide +kernel)
  have w64 : cover Decimal 64 64 :=
    fromTree 64 54 _ (branch p2 1 (branch p5 83 (branch p484153 1 stop))) (by decide +kernel)
  have w65 : cover Decimal 65 65 :=
    fromTree 65 54 _ (branch p2 1 (branch p5 85 (branch p17 1 (branch p19 1 (branch p599 1 stop))))) (by decide +kernel)
  exact (chain (chain (chain (chain w50 w51) (chain w52 w53)) (chain (chain w54 w55) (chain w56 w57))) (chain (chain (chain w58 w59) (chain w60 w61)) (chain (chain w62 w63) (chain w64 w65))))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private theorem chunk66 : cover Decimal 66 81 := by
  have p659 : Nat.Prime 659 := (complete 659 2 3 _ (branch p2 1 (branch p7 1 (branch p47 1 stop))) (by decide +kernel)).1
  have p2393 : Nat.Prime 2393 := (complete 2393 3 3 _ (branch p2 3 (branch p13 1 (branch p23 1 stop))) (by decide +kernel)).1
  have p3691 : Nat.Prime 3691 := (complete 3691 2 3 _ (branch p2 1 (branch p3 2 (branch p5 1 (branch p41 1 stop)))) (by decide +kernel)).1
  have p4003 : Nat.Prime 4003 := (complete 4003 2 3 _ (branch p2 1 (branch p3 1 (branch p23 1 (branch p29 1 stop)))) (by decide +kernel)).1
  have p4679 : Nat.Prime 4679 := (complete 4679 11 4 _ (branch p2 1 (branch p2339 1 stop)) (by decide +kernel)).1
  have p5981 : Nat.Prime 5981 := (complete 5981 3 4 _ (branch p2 2 (branch p5 1 (branch p13 1 (branch p23 1 stop)))) (by decide +kernel)).1
  have p12401 : Nat.Prime 12401 := (complete 12401 3 4 _ (branch p2 4 (branch p5 2 (branch p31 1 stop))) (by decide +kernel)).1
  have p34429 : Nat.Prime 34429 := (complete 34429 2 4 _ (branch p2 2 (branch p3 1 (branch p19 1 (branch p151 1 stop)))) (by decide +kernel)).1
  have p39727 : Nat.Prime 39727 := (complete 39727 3 4 _ (branch p2 1 (branch p3 2 (branch p2207 1 stop))) (by decide +kernel)).1
  have p124153 : Nat.Prime 124153 := (complete 124153 30 5 _ (branch p2 3 (branch p3 1 (branch p7 1 (branch p739 1 stop)))) (by decide +kernel)).1
  have p158909 : Nat.Prime 158909 := (complete 158909 2 5 _ (branch p2 2 (branch p39727 1 stop)) (by decide +kernel)).1
  have p248021 : Nat.Prime 248021 := (complete 248021 2 5 _ (branch p2 2 (branch p5 1 (branch p12401 1 stop))) (by decide +kernel)).1
  have p495973 : Nat.Prime 495973 := (complete 495973 2 5 _ (branch p2 2 (branch p3 2 (branch p23 1 (branch p599 1 stop)))) (by decide +kernel)).1
  have w66 : cover Decimal 66 66 :=
    fromTree 66 55 _ (branch p2 1 (branch p5 87 (branch p71 1 (branch p1091 1 stop)))) (by decide +kernel)
  have w67 : cover Decimal 67 67 :=
    fromTree 67 56 _ (branch p2 1 (branch p5 89 (branch p47 1 (branch p659 1 stop)))) (by decide +kernel)
  have w68 : cover Decimal 68 68 :=
    fromTree 68 57 _ (branch p2 1 (branch p3 2 (branch p5 89 (branch p34429 1 stop)))) (by decide +kernel)
  have w69 : cover Decimal 69 69 :=
    fromTree 69 58 _ (branch p2 1 (branch p5 91 (branch p124153 1 stop))) (by decide +kernel)
  have w70 : cover Decimal 70 70 :=
    fromTree 70 59 _ (branch p2 1 (branch p5 92 (branch p248021 1 stop))) (by decide +kernel)
  have w71 : cover Decimal 71 71 :=
    fromTree 71 59 _ (branch p2 1 (branch p5 93 (branch p495973 1 stop))) (by decide +kernel)
  have w72 : cover Decimal 72 72 :=
    fromTree 72 60 _ (branch p2 1 (branch p3 1 (branch p5 96 (branch p47 1 (branch p281 1 stop))))) (by decide +kernel)
  have w73 : cover Decimal 73 73 :=
    fromTree 73 61 _ (branch p2 1 (branch p3 2 (branch p5 96 (branch p11 1 (branch p4003 1 stop))))) (by decide +kernel)
  have w74 : cover Decimal 74 74 :=
    fromTree 74 62 _ (branch p2 1 (branch p5 98 (branch p158909 1 stop))) (by decide +kernel)
  have w75 : cover Decimal 75 75 :=
    fromTree 75 63 _ (branch p2 1 (branch p5 99 (branch p53 1 (branch p5981 1 stop)))) (by decide +kernel)
  have w76 : cover Decimal 76 76 :=
    fromTree 76 64 _ (branch p2 1 (branch p5 101 (branch p53 1 (branch p2393 1 stop)))) (by decide +kernel)
  have w77 : cover Decimal 77 77 :=
    fromTree 77 64 _ (branch p2 1 (branch p5 102 (branch p7 2 (branch p31 1 (branch p167 1 stop))))) (by decide +kernel)
  have w78 : cover Decimal 78 78 :=
    fromTree 78 65 _ (branch p2 1 (branch p3 1 (branch p5 104 (branch p7 1 (branch p13 1 (branch p373 1 stop)))))) (by decide +kernel)
  have w79 : cover Decimal 79 79 :=
    fromTree 79 66 _ (branch p2 1 (branch p5 106 (branch p11 1 (branch p3691 1 stop)))) (by decide +kernel)
  have w80 : cover Decimal 80 80 :=
    fromTree 80 67 _ (branch p2 1 (branch p3 1 (branch p5 106 (branch p29 1 (branch p4679 1 stop))))) (by decide +kernel)
  have w81 : cover Decimal 81 81 :=
    fromTree 81 68 _ (branch p2 1 (branch p5 109 (branch p13 2 (branch p193 1 stop)))) (by decide +kernel)
  exact (chain (chain (chain (chain w66 w67) (chain w68 w69)) (chain (chain w70 w71) (chain w72 w73))) (chain (chain (chain w74 w75) (chain w76 w77)) (chain (chain w78 w79) (chain w80 w81))))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private theorem chunk82 : cover Decimal 82 97 := by
  have p1117 : Nat.Prime 1117 := (complete 1117 2 3 _ (branch p2 2 (branch p3 2 (branch p31 1 stop))) (by decide +kernel)).1
  have p1543 : Nat.Prime 1543 := (complete 1543 5 3 _ (branch p2 1 (branch p3 1 (branch p257 1 stop))) (by decide +kernel)).1
  have p1873 : Nat.Prime 1873 := (complete 1873 10 3 _ (branch p2 4 (branch p3 2 (branch p13 1 stop))) (by decide +kernel)).1
  have p2099 : Nat.Prime 2099 := (complete 2099 2 3 _ (branch p2 1 (branch p1049 1 stop)) (by decide +kernel)).1
  have p2927 : Nat.Prime 2927 := (complete 2927 5 3 _ (branch p2 1 (branch p7 1 (branch p11 1 (branch p19 1 stop)))) (by decide +kernel)).1
  have p3457 : Nat.Prime 3457 := (complete 3457 7 3 _ (branch p2 7 (branch p3 3 stop)) (by decide +kernel)).1
  have p3719 : Nat.Prime 3719 := (complete 3719 7 3 _ (branch p2 1 (branch p11 1 (branch p13 2 stop))) (by decide +kernel)).1
  have p19087 : Nat.Prime 19087 := (complete 19087 19 4 _ (branch p2 1 (branch p3 1 (branch p3181 1 stop))) (by decide +kernel)).1
  have p416441 : Nat.Prime 416441 := (complete 416441 3 5 _ (branch p2 3 (branch p5 1 (branch p29 1 (branch p359 1 stop)))) (by decide +kernel)).1
  have w82 : cover Decimal 82 82 :=
    fromTree 82 69 _ (branch p2 1 (branch p5 109 (branch p211 1 (branch p1543 1 stop)))) (by decide +kernel)
  have w83 : cover Decimal 83 83 :=
    fromTree 83 69 _ (branch p2 1 (branch p5 112 (branch p7 1 (branch p3719 1 stop)))) (by decide +kernel)
  have w84 : cover Decimal 84 84 :=
    fromTree 84 70 _ (branch p2 1 (branch p5 112 (branch p7 2 (branch p17 1 (branch p313 1 stop))))) (by decide +kernel)
  have w85 : cover Decimal 85 85 :=
    fromTree 85 71 _ (branch p2 1 (branch p3 1 (branch p5 114 (branch p31 1 (branch p1117 1 stop))))) (by decide +kernel)
  have w86 : cover Decimal 86 86 :=
    fromTree 86 72 _ (branch p2 1 (branch p3 2 (branch p5 115 (branch p11 1 (branch p2099 1 stop))))) (by decide +kernel)
  have w87 : cover Decimal 87 87 :=
    fromTree 87 73 _ (branch p2 1 (branch p5 116 (branch p416441 1 stop))) (by decide +kernel)
  have w88 : cover Decimal 88 88 :=
    fromTree 88 74 _ (branch p2 1 (branch p5 118 (branch p89 1 (branch p1873 1 stop)))) (by decide +kernel)
  have w89 : cover Decimal 89 89 :=
    fromTree 89 74 _ (branch p2 1 (branch p3 2 (branch p5 119 (branch p7 1 (branch p11 1 (branch p13 1 (branch p37 1 stop))))))) (by decide +kernel)
  have w90 : cover Decimal 90 90 :=
    fromTree 90 75 _ (branch p2 1 (branch p5 121 (branch p7 1 (branch p19087 1 stop)))) (by decide +kernel)
  have w91 : cover Decimal 91 91 :=
    fromTree 91 76 _ (branch p2 1 (branch p5 122 (branch p7 1 (branch p11 1 (branch p3457 1 stop))))) (by decide +kernel)
  have w92 : cover Decimal 92 92 :=
    fromTree 92 77 _ (branch p2 1 (branch p5 124 (branch p7 3 (branch p311 1 stop)))) (by decide +kernel)
  have w93 : cover Decimal 93 93 :=
    fromTree 93 78 _ (branch p2 1 (branch p5 126 (branch p47 1 (branch p907 1 stop)))) (by decide +kernel)
  have w94 : cover Decimal 94 94 :=
    fromTree 94 79 _ (branch p2 1 (branch p3 1 (branch p5 126 (branch p29 1 (branch p67 1 (branch p73 1 stop)))))) (by decide +kernel)
  have w95 : cover Decimal 95 95 :=
    fromTree 95 79 _ (branch p2 1 (branch p5 128 (branch p13 1 (branch p59 1 (branch p223 1 stop))))) (by decide +kernel)
  have w96 : cover Decimal 96 96 :=
    fromTree 96 80 _ (branch p2 1 (branch p3 1 (branch p5 130 (branch p7 2 (branch p463 1 stop))))) (by decide +kernel)
  have w97 : cover Decimal 97 97 :=
    fromTree 97 81 _ (branch p2 1 (branch p5 131 (branch p47 1 (branch p2927 1 stop)))) (by decide +kernel)
  exact (chain (chain (chain (chain w82 w83) (chain w84 w85)) (chain (chain w86 w87) (chain w88 w89))) (chain (chain (chain w90 w91) (chain w92 w93)) (chain (chain w94 w95) (chain w96 w97))))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private theorem chunk98 : cover Decimal 98 113 := by
  have p1277 : Nat.Prime 1277 := (complete 1277 2 3 _ (branch p2 2 (branch p11 1 (branch p29 1 stop))) (by decide +kernel)).1
  have p1361 : Nat.Prime 1361 := (complete 1361 3 3 _ (branch p2 4 (branch p5 1 (branch p17 1 stop))) (by decide +kernel)).1
  have p1439 : Nat.Prime 1439 := (complete 1439 7 3 _ (branch p2 1 (branch p719 1 stop)) (by decide +kernel)).1
  have p3461 : Nat.Prime 3461 := (complete 3461 2 3 _ (branch p2 2 (branch p5 1 (branch p173 1 stop))) (by decide +kernel)).1
  have p5281 : Nat.Prime 5281 := (complete 5281 7 4 _ (branch p2 5 (branch p3 1 (branch p5 1 (branch p11 1 stop)))) (by decide +kernel)).1
  have p6121 : Nat.Prime 6121 := (complete 6121 7 4 _ (branch p2 3 (branch p3 2 (branch p5 1 (branch p17 1 stop)))) (by decide +kernel)).1
  have p9511 : Nat.Prime 9511 := (complete 9511 3 4 _ (branch p2 1 (branch p3 1 (branch p5 1 (branch p317 1 stop)))) (by decide +kernel)).1
  have p10903 : Nat.Prime 10903 := (complete 10903 3 4 _ (branch p2 1 (branch p3 1 (branch p23 1 (branch p79 1 stop)))) (by decide +kernel)).1
  have p43613 : Nat.Prime 43613 := (complete 43613 2 4 _ (branch p2 2 (branch p10903 1 stop)) (by decide +kernel)).1
  have p95231 : Nat.Prime 95231 := (complete 95231 11 5 _ (branch p2 1 (branch p5 1 (branch p89 1 (branch p107 1 stop)))) (by decide +kernel)).1
  have p143401 : Nat.Prime 143401 := (complete 143401 13 5 _ (branch p2 3 (branch p3 1 (branch p5 2 (branch p239 1 stop)))) (by decide +kernel)).1
  have p178781 : Nat.Prime 178781 := (complete 178781 2 5 _ (branch p2 2 (branch p5 1 (branch p7 1 (branch p1277 1 stop)))) (by decide +kernel)).1
  have p224209 : Nat.Prime 224209 := (complete 224209 7 5 _ (branch p2 4 (branch p3 4 (branch p173 1 stop))) (by decide +kernel)).1
  have p274457 : Nat.Prime 274457 := (complete 274457 3 5 _ (branch p2 3 (branch p7 1 (branch p13 2 (branch p29 1 stop)))) (by decide +kernel)).1
  have w98 : cover Decimal 98 98 :=
    fromTree 98 82 _ (branch p2 1 (branch p5 132 (branch p274457 1 stop))) (by decide +kernel)
  have w99 : cover Decimal 99 99 :=
    fromTree 99 83 _ (branch p2 1 (branch p5 134 (branch p7 1 (branch p79 1 (branch p197 1 stop))))) (by decide +kernel)
  have w100 : cover Decimal 100 100 :=
    fromTree 100 84 _ (branch p2 1 (branch p5 136 (branch p43613 1 stop))) (by decide +kernel)
  have w101 : cover Decimal 101 101 :=
    fromTree 101 84 _ (branch p2 1 (branch p3 1 (branch p5 136 (branch p101 1 (branch p1439 1 stop))))) (by decide +kernel)
  have w102 : cover Decimal 102 102 :=
    fromTree 102 85 _ (branch p2 1 (branch p3 1 (branch p5 138 (branch p11 1 (branch p5281 1 stop))))) (by decide +kernel)
  have w103 : cover Decimal 103 103 :=
    fromTree 103 86 _ (branch p2 1 (branch p3 1 (branch p5 139 (branch p19 1 (branch p6121 1 stop))))) (by decide +kernel)
  have w104 : cover Decimal 104 104 :=
    fromTree 104 87 _ (branch p2 1 (branch p3 1 (branch p5 142 (branch p11 1 (branch p853 1 stop))))) (by decide +kernel)
  have w105 : cover Decimal 105 105 :=
    fromTree 105 88 _ (branch p2 1 (branch p5 143 (branch p41 1 (branch p1361 1 stop)))) (by decide +kernel)
  have w106 : cover Decimal 106 106 :=
    fromTree 106 89 _ (branch p2 1 (branch p3 1 (branch p5 144 (branch p17 1 (branch p2207 1 stop))))) (by decide +kernel)
  have w107 : cover Decimal 107 107 :=
    fromTree 107 89 _ (branch p2 1 (branch p5 145 (branch p224209 1 stop))) (by decide +kernel)
  have w108 : cover Decimal 108 108 :=
    fromTree 108 90 _ (branch p2 1 (branch p5 146 (branch p47 1 (branch p9511 1 stop)))) (by decide +kernel)
  have w109 : cover Decimal 109 109 :=
    fromTree 109 91 _ (branch p2 1 (branch p5 148 (branch p178781 1 stop))) (by decide +kernel)
  have w110 : cover Decimal 110 110 :=
    fromTree 110 92 _ (branch p2 1 (branch p3 2 (branch p5 149 (branch p7 1 (branch p53 1 (branch p107 1 stop)))))) (by decide +kernel)
  have w111 : cover Decimal 111 111 :=
    fromTree 111 93 _ (branch p2 1 (branch p5 151 (branch p143401 1 stop))) (by decide +kernel)
  have w112 : cover Decimal 112 112 :=
    fromTree 112 94 _ (branch p2 1 (branch p3 1 (branch p5 152 (branch p95231 1 stop)))) (by decide +kernel)
  have w113 : cover Decimal 113 113 :=
    fromTree 113 94 _ (branch p2 1 (branch p3 1 (branch p5 154 (branch p11 1 (branch p3461 1 stop))))) (by decide +kernel)
  exact (chain (chain (chain (chain w98 w99) (chain w100 w101)) (chain (chain w102 w103) (chain w104 w105))) (chain (chain (chain w106 w107) (chain w108 w109)) (chain (chain w110 w111) (chain w112 w113))))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private theorem chunk114 : cover Decimal 114 129 := by
  have p367 : Nat.Prime 367 := (complete 367 6 3 _ (branch p2 1 (branch p3 1 (branch p61 1 stop))) (by decide +kernel)).1
  have p631 : Nat.Prime 631 := (complete 631 3 3 _ (branch p2 1 (branch p3 2 (branch p5 1 (branch p7 1 stop)))) (by decide +kernel)).1
  have p773 : Nat.Prime 773 := (complete 773 2 3 _ (branch p2 2 (branch p193 1 stop)) (by decide +kernel)).1
  have p937 : Nat.Prime 937 := (complete 937 5 3 _ (branch p2 3 (branch p3 2 (branch p13 1 stop))) (by decide +kernel)).1
  have p2287 : Nat.Prime 2287 := (complete 2287 19 3 _ (branch p2 1 (branch p3 2 (branch p127 1 stop))) (by decide +kernel)).1
  have p3011 : Nat.Prime 3011 := (complete 3011 2 3 _ (branch p2 1 (branch p5 1 (branch p7 1 (branch p43 1 stop)))) (by decide +kernel)).1
  have p5077 : Nat.Prime 5077 := (complete 5077 2 4 _ (branch p2 2 (branch p3 3 (branch p47 1 stop))) (by decide +kernel)).1
  have p7603 : Nat.Prime 7603 := (complete 7603 2 4 _ (branch p2 1 (branch p3 1 (branch p7 1 (branch p181 1 stop)))) (by decide +kernel)).1
  have p10453 : Nat.Prime 10453 := (complete 10453 5 4 _ (branch p2 2 (branch p3 1 (branch p13 1 (branch p67 1 stop)))) (by decide +kernel)).1
  have p79939 : Nat.Prime 79939 := (complete 79939 3 5 _ (branch p2 1 (branch p3 2 (branch p4441 1 stop))) (by decide +kernel)).1
  have p124759 : Nat.Prime 124759 := (complete 124759 6 5 _ (branch p2 1 (branch p3 2 (branch p29 1 (branch p239 1 stop)))) (by decide +kernel)).1
  have p146173 : Nat.Prime 146173 := (complete 146173 5 5 _ (branch p2 2 (branch p3 1 (branch p13 1 (branch p937 1 stop)))) (by decide +kernel)).1
  have p152311 : Nat.Prime 152311 := (complete 152311 12 5 _ (branch p2 1 (branch p3 1 (branch p5 1 (branch p5077 1 stop)))) (by decide +kernel)).1
  have p234781 : Nat.Prime 234781 := (complete 234781 6 5 _ (branch p2 2 (branch p3 1 (branch p5 1 (branch p7 1 (branch p13 1 (branch p43 1 stop)))))) (by decide +kernel)).1
  have w114 : cover Decimal 114 114 :=
    fromTree 114 95 _ (branch p2 1 (branch p3 1 (branch p5 155 (branch p11 2 (branch p631 1 stop))))) (by decide +kernel)
  have w115 : cover Decimal 115 115 :=
    fromTree 115 96 _ (branch p2 1 (branch p3 1 (branch p5 156 (branch p152311 1 stop)))) (by decide +kernel)
  have w116 : cover Decimal 116 116 :=
    fromTree 116 97 _ (branch p2 1 (branch p3 3 (branch p5 158 (branch p13 1 (branch p523 1 stop))))) (by decide +kernel)
  have w117 : cover Decimal 117 117 :=
    fromTree 117 98 _ (branch p2 1 (branch p5 159 (branch p7 1 (branch p19 1 (branch p2749 1 stop))))) (by decide +kernel)
  have w118 : cover Decimal 118 118 :=
    fromTree 118 98 _ (branch p2 1 (branch p5 161 (branch p146173 1 stop))) (by decide +kernel)
  have w119 : cover Decimal 119 119 :=
    fromTree 119 99 _ (branch p2 1 (branch p3 2 (branch p5 162 (branch p19 1 (branch p29 1 (branch p59 1 stop)))))) (by decide +kernel)
  have w120 : cover Decimal 120 120 :=
    fromTree 120 100 _ (branch p2 1 (branch p3 2 (branch p5 164 (branch p17 1 (branch p773 1 stop))))) (by decide +kernel)
  have w121 : cover Decimal 121 121 :=
    fromTree 121 101 _ (branch p2 1 (branch p5 165 (branch p234781 1 stop))) (by decide +kernel)
  have w122 : cover Decimal 122 122 :=
    fromTree 122 102 _ (branch p2 1 (branch p3 2 (branch p5 167 (branch p10453 1 stop)))) (by decide +kernel)
  have w123 : cover Decimal 123 123 :=
    fromTree 123 103 _ (branch p2 1 (branch p3 2 (branch p5 168 (branch p7 1 (branch p3011 1 stop))))) (by decide +kernel)
  have w124 : cover Decimal 124 124 :=
    fromTree 124 103 _ (branch p2 1 (branch p3 1 (branch p5 169 (branch p124759 1 stop)))) (by decide +kernel)
  have w125 : cover Decimal 125 125 :=
    fromTree 125 104 _ (branch p2 1 (branch p5 172 (branch p29 1 (branch p1033 1 stop)))) (by decide +kernel)
  have w126 : cover Decimal 126 126 :=
    fromTree 126 105 _ (branch p2 1 (branch p5 172 (branch p131 1 (branch p2287 1 stop)))) (by decide +kernel)
  have w127 : cover Decimal 127 127 :=
    fromTree 127 106 _ (branch p2 1 (branch p3 1 (branch p5 174 (branch p109 1 (branch p367 1 stop))))) (by decide +kernel)
  have w128 : cover Decimal 128 128 :=
    fromTree 128 107 _ (branch p2 1 (branch p3 1 (branch p5 175 (branch p79939 1 stop)))) (by decide +kernel)
  have w129 : cover Decimal 129 129 :=
    fromTree 129 108 _ (branch p2 1 (branch p3 2 (branch p5 176 (branch p7 1 (branch p7603 1 stop))))) (by decide +kernel)
  exact (chain (chain (chain (chain w114 w115) (chain w116 w117)) (chain (chain w118 w119) (chain w120 w121))) (chain (chain (chain w122 w123) (chain w124 w125)) (chain (chain w126 w127) (chain w128 w129))))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private theorem chunk130 : cover Decimal 130 145 := by
  have p1123 : Nat.Prime 1123 := (complete 1123 2 3 _ (branch p2 1 (branch p3 1 (branch p11 1 (branch p17 1 stop)))) (by decide +kernel)).1
  have p1279 : Nat.Prime 1279 := (complete 1279 3 3 _ (branch p2 1 (branch p3 2 (branch p71 1 stop))) (by decide +kernel)).1
  have p1559 : Nat.Prime 1559 := (complete 1559 19 3 _ (branch p2 1 (branch p19 1 (branch p41 1 stop))) (by decide +kernel)).1
  have p2131 : Nat.Prime 2131 := (complete 2131 2 3 _ (branch p2 1 (branch p3 1 (branch p5 1 (branch p71 1 stop)))) (by decide +kernel)).1
  have p2797 : Nat.Prime 2797 := (complete 2797 2 3 _ (branch p2 2 (branch p3 1 (branch p233 1 stop))) (by decide +kernel)).1
  have p3119 : Nat.Prime 3119 := (complete 3119 7 3 _ (branch p2 1 (branch p1559 1 stop)) (by decide +kernel)).1
  have p5051 : Nat.Prime 5051 := (complete 5051 2 4 _ (branch p2 1 (branch p5 2 (branch p101 1 stop))) (by decide +kernel)).1
  have p7481 : Nat.Prime 7481 := (complete 7481 6 4 _ (branch p2 3 (branch p5 1 (branch p11 1 (branch p17 1 stop)))) (by decide +kernel)).1
  have p8209 : Nat.Prime 8209 := (complete 8209 7 4 _ (branch p2 4 (branch p3 3 (branch p19 1 stop))) (by decide +kernel)).1
  have p10259 : Nat.Prime 10259 := (complete 10259 2 4 _ (branch p2 1 (branch p23 1 (branch p223 1 stop))) (by decide +kernel)).1
  have p34061 : Nat.Prime 34061 := (complete 34061 2 4 _ (branch p2 2 (branch p5 1 (branch p13 1 (branch p131 1 stop)))) (by decide +kernel)).1
  have p98473 : Nat.Prime 98473 := (complete 98473 10 5 _ (branch p2 3 (branch p3 1 (branch p11 1 (branch p373 1 stop)))) (by decide +kernel)).1
  have p100693 : Nat.Prime 100693 := (complete 100693 2 5 _ (branch p2 2 (branch p3 2 (branch p2797 1 stop))) (by decide +kernel)).1
  have w130 : cover Decimal 130 130 :=
    fromTree 130 108 _ (branch p2 1 (branch p3 1 (branch p5 178 (branch p19 1 (branch p3361 1 stop))))) (by decide +kernel)
  have w131 : cover Decimal 131 131 :=
    fromTree 131 109 _ (branch p2 1 (branch p3 1 (branch p5 179 (branch p41 1 (branch p3119 1 stop))))) (by decide +kernel)
  have w132 : cover Decimal 132 132 :=
    fromTree 132 110 _ (branch p2 1 (branch p3 1 (branch p5 182 (branch p10259 1 stop)))) (by decide +kernel)
  have w133 : cover Decimal 133 133 :=
    fromTree 133 111 _ (branch p2 1 (branch p3 2 (branch p5 182 (branch p34061 1 stop)))) (by decide +kernel)
  have w134 : cover Decimal 134 134 :=
    fromTree 134 112 _ (branch p2 1 (branch p3 2 (branch p5 184 (branch p73 1 (branch p193 1 stop))))) (by decide +kernel)
  have w135 : cover Decimal 135 135 :=
    fromTree 135 113 _ (branch p2 1 (branch p3 1 (branch p5 185 (branch p17 2 (branch p283 1 stop))))) (by decide +kernel)
  have w136 : cover Decimal 136 136 :=
    fromTree 136 113 _ (branch p2 1 (branch p5 187 (branch p98473 1 stop))) (by decide +kernel)
  have w137 : cover Decimal 137 137 :=
    fromTree 137 114 _ (branch p2 1 (branch p3 1 (branch p5 188 (branch p13 1 (branch p5051 1 stop))))) (by decide +kernel)
  have w138 : cover Decimal 138 138 :=
    fromTree 138 115 _ (branch p2 1 (branch p5 189 (branch p307 1 (branch p1279 1 stop)))) (by decide +kernel)
  have w139 : cover Decimal 139 139 :=
    fromTree 139 116 _ (branch p2 1 (branch p3 1 (branch p5 191 (branch p7 1 (branch p7481 1 stop))))) (by decide +kernel)
  have w140 : cover Decimal 140 140 :=
    fromTree 140 117 _ (branch p2 1 (branch p5 194 (branch p73 1 (branch p173 1 stop)))) (by decide +kernel)
  have w141 : cover Decimal 141 141 :=
    fromTree 141 118 _ (branch p2 1 (branch p5 194 (branch p59 1 (branch p2131 1 stop)))) (by decide +kernel)
  have w142 : cover Decimal 142 142 :=
    fromTree 142 118 _ (branch p2 1 (branch p5 195 (branch p13 1 (branch p139 2 stop)))) (by decide +kernel)
  have w143 : cover Decimal 143 143 :=
    fromTree 143 119 _ (branch p2 1 (branch p5 197 (branch p100693 1 stop))) (by decide +kernel)
  have w144 : cover Decimal 144 144 :=
    fromTree 144 120 _ (branch p2 1 (branch p5 198 (branch p179 1 (branch p1123 1 stop)))) (by decide +kernel)
  have w145 : cover Decimal 145 145 :=
    fromTree 145 121 _ (branch p2 1 (branch p5 199 (branch p7 2 (branch p8209 1 stop)))) (by decide +kernel)
  exact (chain (chain (chain (chain w130 w131) (chain w132 w133)) (chain (chain w134 w135) (chain w136 w137))) (chain (chain (chain w138 w139) (chain w140 w141)) (chain (chain w142 w143) (chain w144 w145))))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private theorem chunk146 : cover Decimal 146 161 := by
  have p1489 : Nat.Prime 1489 := (complete 1489 14 3 _ (branch p2 4 (branch p3 1 (branch p31 1 stop))) (by decide +kernel)).1
  have p2753 : Nat.Prime 2753 := (complete 2753 3 3 _ (branch p2 6 (branch p43 1 stop)) (by decide +kernel)).1
  have p3547 : Nat.Prime 3547 := (complete 3547 2 3 _ (branch p2 1 (branch p3 2 (branch p197 1 stop))) (by decide +kernel)).1
  have p4057 : Nat.Prime 4057 := (complete 4057 5 3 _ (branch p2 3 (branch p3 1 (branch p13 2 stop))) (by decide +kernel)).1
  have p8443 : Nat.Prime 8443 := (complete 8443 2 4 _ (branch p2 1 (branch p3 2 (branch p7 1 (branch p67 1 stop)))) (by decide +kernel)).1
  have p10613 : Nat.Prime 10613 := (complete 10613 2 4 _ (branch p2 2 (branch p7 1 (branch p379 1 stop))) (by decide +kernel)).1
  have p14947 : Nat.Prime 14947 := (complete 14947 2 4 _ (branch p2 1 (branch p3 1 (branch p47 1 (branch p53 1 stop)))) (by decide +kernel)).1
  have p16229 : Nat.Prime 16229 := (complete 16229 2 4 _ (branch p2 2 (branch p4057 1 stop)) (by decide +kernel)).1
  have p22481 : Nat.Prime 22481 := (complete 22481 3 4 _ (branch p2 4 (branch p5 1 (branch p281 1 stop))) (by decide +kernel)).1
  have p33773 : Nat.Prime 33773 := (complete 33773 2 4 _ (branch p2 2 (branch p8443 1 stop)) (by decide +kernel)).1
  have p35251 : Nat.Prime 35251 := (complete 35251 3 4 _ (branch p2 1 (branch p3 1 (branch p5 3 (branch p47 1 stop)))) (by decide +kernel)).1
  have p44963 : Nat.Prime 44963 := (complete 44963 2 4 _ (branch p2 1 (branch p22481 1 stop)) (by decide +kernel)).1
  have p161149 : Nat.Prime 161149 := (complete 161149 2 5 _ (branch p2 2 (branch p3 1 (branch p13 1 (branch p1033 1 stop)))) (by decide +kernel)).1
  have p206273 : Nat.Prime 206273 := (complete 206273 3 5 _ (branch p2 6 (branch p11 1 (branch p293 1 stop))) (by decide +kernel)).1
  have p257797 : Nat.Prime 257797 := (complete 257797 2 5 _ (branch p2 2 (branch p3 3 (branch p7 1 (branch p11 1 (branch p31 1 stop))))) (by decide +kernel)).1
  have p339617 : Nat.Prime 339617 := (complete 339617 3 5 _ (branch p2 5 (branch p10613 1 stop)) (by decide +kernel)).1
  have w146 : cover Decimal 146 146 :=
    fromTree 146 122 _ (branch p2 1 (branch p5 201 (branch p161149 1 stop))) (by decide +kernel)
  have w147 : cover Decimal 147 147 :=
    fromTree 147 123 _ (branch p2 1 (branch p3 2 (branch p5 202 (branch p13 1 (branch p2753 1 stop))))) (by decide +kernel)
  have w148 : cover Decimal 148 148 :=
    fromTree 148 123 _ (branch p2 1 (branch p5 204 (branch p13 1 (branch p47 1 (branch p211 1 stop))))) (by decide +kernel)
  have w149 : cover Decimal 149 149 :=
    fromTree 149 124 _ (branch p2 1 (branch p5 205 (branch p257797 1 stop))) (by decide +kernel)
  have w150 : cover Decimal 150 150 :=
    fromTree 150 125 _ (branch p2 1 (branch p5 207 (branch p7 1 (branch p14947 1 stop)))) (by decide +kernel)
  have w151 : cover Decimal 151 151 :=
    fromTree 151 126 _ (branch p2 1 (branch p5 208 (branch p206273 1 stop))) (by decide +kernel)
  have w152 : cover Decimal 152 152 :=
    fromTree 152 127 _ (branch p2 1 (branch p5 209 (branch p277 1 (branch p1489 1 stop)))) (by decide +kernel)
  have w153 : cover Decimal 153 153 :=
    fromTree 153 128 _ (branch p2 1 (branch p5 211 (branch p7 2 (branch p3361 1 stop)))) (by decide +kernel)
  have w154 : cover Decimal 154 154 :=
    fromTree 154 128 _ (branch p2 1 (branch p5 212 (branch p7 1 (branch p31 1 (branch p37 1 (branch p41 1 stop)))))) (by decide +kernel)
  have w155 : cover Decimal 155 155 :=
    fromTree 155 129 _ (branch p2 1 (branch p3 1 (branch p5 214 (branch p44963 1 stop)))) (by decide +kernel)
  have w156 : cover Decimal 156 156 :=
    fromTree 156 130 _ (branch p2 1 (branch p3 1 (branch p5 217 (branch p3547 1 stop)))) (by decide +kernel)
  have w157 : cover Decimal 157 157 :=
    fromTree 157 131 _ (branch p2 1 (branch p3 1 (branch p5 217 (branch p35251 1 stop)))) (by decide +kernel)
  have w158 : cover Decimal 158 158 :=
    fromTree 158 132 _ (branch p2 1 (branch p5 218 (branch p13 1 (branch p16229 1 stop)))) (by decide +kernel)
  have w159 : cover Decimal 159 159 :=
    fromTree 159 133 _ (branch p2 1 (branch p5 219 (branch p31 1 (branch p61 1 (branch p223 1 stop))))) (by decide +kernel)
  have w160 : cover Decimal 160 160 :=
    fromTree 160 133 _ (branch p2 1 (branch p5 222 (branch p33773 1 stop))) (by decide +kernel)
  have w161 : cover Decimal 161 161 :=
    fromTree 161 134 _ (branch p2 1 (branch p5 222 (branch p339617 1 stop))) (by decide +kernel)
  exact (chain (chain (chain (chain w146 w147) (chain w148 w149)) (chain (chain w150 w151) (chain w152 w153))) (chain (chain (chain w154 w155) (chain w156 w157)) (chain (chain w158 w159) (chain w160 w161))))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private theorem chunk162 : cover Decimal 162 177 := by
  have p2741 : Nat.Prime 2741 := (complete 2741 2 3 _ (branch p2 2 (branch p5 1 (branch p137 1 stop))) (by decide +kernel)).1
  have p5779 : Nat.Prime 5779 := (complete 5779 2 4 _ (branch p2 1 (branch p3 3 (branch p107 1 stop))) (by decide +kernel)).1
  have p13297 : Nat.Prime 13297 := (complete 13297 5 4 _ (branch p2 4 (branch p3 1 (branch p277 1 stop))) (by decide +kernel)).1
  have p19681 : Nat.Prime 19681 := (complete 19681 11 4 _ (branch p2 5 (branch p3 1 (branch p5 1 (branch p41 1 stop)))) (by decide +kernel)).1
  have p28537 : Nat.Prime 28537 := (complete 28537 5 4 _ (branch p2 3 (branch p3 1 (branch p29 1 (branch p41 1 stop)))) (by decide +kernel)).1
  have p432277 : Nat.Prime 432277 := (complete 432277 2 5 _ (branch p2 2 (branch p3 1 (branch p13 1 (branch p17 1 (branch p163 1 stop))))) (by decide +kernel)).1
  have w162 : cover Decimal 162 162 :=
    fromTree 162 135 _ (branch p2 1 (branch p3 1 (branch p5 224 (branch p79 1 (branch p569 1 stop))))) (by decide +kernel)
  have w163 : cover Decimal 163 163 :=
    fromTree 163 136 _ (branch p2 1 (branch p5 226 (branch p173 1 (branch p313 1 stop)))) (by decide +kernel)
  have w164 : cover Decimal 164 164 :=
    fromTree 164 137 _ (branch p2 1 (branch p5 227 (branch p19 1 (branch p5779 1 stop)))) (by decide +kernel)
  have w165 : cover Decimal 165 165 :=
    fromTree 165 138 _ (branch p2 1 (branch p3 1 (branch p5 228 (branch p7 1 (branch p43 1 (branch p239 1 stop)))))) (by decide +kernel)
  have w166 : cover Decimal 166 166 :=
    fromTree 166 138 _ (branch p2 1 (branch p5 229 (branch p432277 1 stop))) (by decide +kernel)
  have w167 : cover Decimal 167 167 :=
    fromTree 167 139 _ (branch p2 1 (branch p5 231 (branch p13 1 (branch p13297 1 stop)))) (by decide +kernel)
  have w168 : cover Decimal 168 168 :=
    fromTree 168 140 _ (branch p2 1 (branch p3 1 (branch p5 232 (branch p31 1 (branch p47 1 (branch p79 1 stop)))))) (by decide +kernel)
  have w169 : cover Decimal 169 169 :=
    fromTree 169 141 _ (branch p2 1 (branch p3 1 (branch p5 234 (branch p13 1 (branch p53 1 (branch p67 1 stop)))))) (by decide +kernel)
  have w170 : cover Decimal 170 170 :=
    fromTree 170 142 _ (branch p2 1 (branch p3 1 (branch p5 235 (branch p281 1 (branch p331 1 stop))))) (by decide +kernel)
  have w171 : cover Decimal 171 171 :=
    fromTree 171 143 _ (branch p2 1 (branch p5 237 (branch p103 1 (branch p1087 1 stop)))) (by decide +kernel)
  have w172 : cover Decimal 172 172 :=
    fromTree 172 143 _ (branch p2 1 (branch p3 2 (branch p5 238 (branch p73 1 (branch p337 1 stop))))) (by decide +kernel)
  have w173 : cover Decimal 173 173 :=
    fromTree 173 144 _ (branch p2 1 (branch p5 239 (branch p7 1 (branch p83 1 (branch p761 1 stop))))) (by decide +kernel)
  have w174 : cover Decimal 174 174 :=
    fromTree 174 145 _ (branch p2 1 (branch p3 2 (branch p5 241 (branch p19681 1 stop)))) (by decide +kernel)
  have w175 : cover Decimal 175 175 :=
    fromTree 175 146 _ (branch p2 1 (branch p3 1 (branch p5 242 (branch p43 1 (branch p2741 1 stop))))) (by decide +kernel)
  have w176 : cover Decimal 176 176 :=
    fromTree 176 147 _ (branch p2 1 (branch p5 245 (branch p28537 1 stop))) (by decide +kernel)
  have w177 : cover Decimal 177 177 :=
    fromTree 177 147 _ (branch p2 1 (branch p5 247 (branch p11 1 (branch p1031 1 stop)))) (by decide +kernel)
  exact (chain (chain (chain (chain w162 w163) (chain w164 w165)) (chain (chain w166 w167) (chain w168 w169))) (chain (chain (chain w170 w171) (chain w172 w173)) (chain (chain w174 w175) (chain w176 w177))))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private theorem chunk178 : cover Decimal 178 193 := by
  have p827 : Nat.Prime 827 := (complete 827 2 3 _ (branch p2 1 (branch p7 1 (branch p59 1 stop))) (by decide +kernel)).1
  have p1069 : Nat.Prime 1069 := (complete 1069 6 3 _ (branch p2 2 (branch p3 1 (branch p89 1 stop))) (by decide +kernel)).1
  have p1327 : Nat.Prime 1327 := (complete 1327 3 3 _ (branch p2 1 (branch p3 1 (branch p13 1 (branch p17 1 stop)))) (by decide +kernel)).1
  have p2437 : Nat.Prime 2437 := (complete 2437 2 3 _ (branch p2 2 (branch p3 1 (branch p7 1 (branch p29 1 stop)))) (by decide +kernel)).1
  have p4261 : Nat.Prime 4261 := (complete 4261 2 4 _ (branch p2 2 (branch p3 1 (branch p5 1 (branch p71 1 stop)))) (by decide +kernel)).1
  have p6829 : Nat.Prime 6829 := (complete 6829 2 4 _ (branch p2 2 (branch p3 1 (branch p569 1 stop))) (by decide +kernel)).1
  have p8243 : Nat.Prime 8243 := (complete 8243 2 4 _ (branch p2 1 (branch p13 1 (branch p317 1 stop))) (by decide +kernel)).1
  have p16183 : Nat.Prime 16183 := (complete 16183 3 4 _ (branch p2 1 (branch p3 2 (branch p29 1 (branch p31 1 stop)))) (by decide +kernel)).1
  have p16481 : Nat.Prime 16481 := (complete 16481 6 4 _ (branch p2 5 (branch p5 1 (branch p103 1 stop))) (by decide +kernel)).1
  have p38959 : Nat.Prime 38959 := (complete 38959 3 4 _ (branch p2 1 (branch p3 1 (branch p43 1 (branch p151 1 stop)))) (by decide +kernel)).1
  have p62003 : Nat.Prime 62003 := (complete 62003 2 4 _ (branch p2 1 (branch p29 1 (branch p1069 1 stop))) (by decide +kernel)).1
  have p226913 : Nat.Prime 226913 := (complete 226913 3 5 _ (branch p2 5 (branch p7 1 (branch p1013 1 stop))) (by decide +kernel)).1
  have p296749 : Nat.Prime 296749 := (complete 296749 2 5 _ (branch p2 2 (branch p3 2 (branch p8243 1 stop))) (by decide +kernel)).1
  have p371561 : Nat.Prime 371561 := (complete 371561 3 5 _ (branch p2 3 (branch p5 1 (branch p7 1 (branch p1327 1 stop)))) (by decide +kernel)).1
  have w178 : cover Decimal 178 178 :=
    fromTree 178 148 _ (branch p2 1 (branch p5 247 (branch p7 1 (branch p16183 1 stop)))) (by decide +kernel)
  have w179 : cover Decimal 179 179 :=
    fromTree 179 149 _ (branch p2 1 (branch p5 248 (branch p226913 1 stop))) (by decide +kernel)
  have w180 : cover Decimal 180 180 :=
    fromTree 180 150 _ (branch p2 1 (branch p3 2 (branch p5 249 (branch p67 1 (branch p751 1 stop))))) (by decide +kernel)
  have w181 : cover Decimal 181 181 :=
    fromTree 181 151 _ (branch p2 1 (branch p3 1 (branch p5 251 (branch p73 1 (branch p827 1 stop))))) (by decide +kernel)
  have w182 : cover Decimal 182 182 :=
    fromTree 182 152 _ (branch p2 1 (branch p5 252 (branch p53 1 (branch p6829 1 stop)))) (by decide +kernel)
  have w183 : cover Decimal 183 183 :=
    fromTree 183 152 _ (branch p2 1 (branch p3 1 (branch p5 256 (branch p1931 1 stop)))) (by decide +kernel)
  have w184 : cover Decimal 184 184 :=
    fromTree 184 153 _ (branch p2 1 (branch p3 1 (branch p5 257 (branch p7 2 (branch p79 1 stop))))) (by decide +kernel)
  have w185 : cover Decimal 185 185 :=
    fromTree 185 154 _ (branch p2 1 (branch p3 1 (branch p5 257 (branch p38959 1 stop)))) (by decide +kernel)
  have w186 : cover Decimal 186 186 :=
    fromTree 186 155 _ (branch p2 1 (branch p5 259 (branch p7 1 (branch p59 1 (branch p113 1 stop))))) (by decide +kernel)
  have w187 : cover Decimal 187 187 :=
    fromTree 187 156 _ (branch p2 1 (branch p5 259 (branch p109 1 (branch p4261 1 stop)))) (by decide +kernel)
  have w188 : cover Decimal 188 188 :=
    fromTree 188 157 _ (branch p2 1 (branch p3 1 (branch p5 261 (branch p62003 1 stop)))) (by decide +kernel)
  have w189 : cover Decimal 189 189 :=
    fromTree 189 157 _ (branch p2 1 (branch p5 262 (branch p371561 1 stop))) (by decide +kernel)
  have w190 : cover Decimal 190 190 :=
    fromTree 190 158 _ (branch p2 1 (branch p3 2 (branch p5 264 (branch p16481 1 stop)))) (by decide +kernel)
  have w191 : cover Decimal 191 191 :=
    fromTree 191 159 _ (branch p2 1 (branch p5 265 (branch p296749 1 stop))) (by decide +kernel)
  have w192 : cover Decimal 192 192 :=
    fromTree 192 160 _ (branch p2 1 (branch p5 267 (branch p7 2 (branch p2437 1 stop)))) (by decide +kernel)
  have w193 : cover Decimal 193 193 :=
    fromTree 193 161 _ (branch p2 1 (branch p3 1 (branch p5 268 (branch p23 1 (branch p3449 1 stop))))) (by decide +kernel)
  exact (chain (chain (chain (chain w178 w179) (chain w180 w181)) (chain (chain w182 w183) (chain w184 w185))) (chain (chain (chain w186 w187) (chain w188 w189)) (chain (chain w190 w191) (chain w192 w193))))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private theorem chunk194 : cover Decimal 194 209 := by
  have p769 : Nat.Prime 769 := (complete 769 11 3 _ (branch p2 8 (branch p3 1 stop)) (by decide +kernel)).1
  have p809 : Nat.Prime 809 := (complete 809 3 3 _ (branch p2 3 (branch p101 1 stop)) (by decide +kernel)).1
  have p1429 : Nat.Prime 1429 := (complete 1429 6 3 _ (branch p2 2 (branch p3 1 (branch p7 1 (branch p17 1 stop)))) (by decide +kernel)).1
  have p1619 : Nat.Prime 1619 := (complete 1619 2 3 _ (branch p2 1 (branch p809 1 stop)) (by decide +kernel)).1
  have p3041 : Nat.Prime 3041 := (complete 3041 3 3 _ (branch p2 5 (branch p5 1 (branch p19 1 stop))) (by decide +kernel)).1
  have p3907 : Nat.Prime 3907 := (complete 3907 2 3 _ (branch p2 1 (branch p3 2 (branch p7 1 (branch p31 1 stop)))) (by decide +kernel)).1
  have p15073 : Nat.Prime 15073 := (complete 15073 5 4 _ (branch p2 5 (branch p3 1 (branch p157 1 stop))) (by decide +kernel)).1
  have p32381 : Nat.Prime 32381 := (complete 32381 2 4 _ (branch p2 2 (branch p5 1 (branch p1619 1 stop))) (by decide +kernel)).1
  have p60821 : Nat.Prime 60821 := (complete 60821 2 4 _ (branch p2 2 (branch p5 1 (branch p3041 1 stop))) (by decide +kernel)).1
  have p64763 : Nat.Prime 64763 := (complete 64763 2 4 _ (branch p2 1 (branch p32381 1 stop)) (by decide +kernel)).1
  have p66467 : Nat.Prime 66467 := (complete 66467 2 5 _ (branch p2 1 (branch p167 1 (branch p199 1 stop))) (by decide +kernel)).1
  have p125737 : Nat.Prime 125737 := (complete 125737 5 5 _ (branch p2 3 (branch p3 1 (branch p13 2 (branch p31 1 stop)))) (by decide +kernel)).1
  have w194 : cover Decimal 194 194 :=
    fromTree 194 162 _ (branch p2 1 (branch p3 2 (branch p5 269 (branch p37 1 (branch p1429 1 stop))))) (by decide +kernel)
  have w195 : cover Decimal 195 195 :=
    fromTree 195 162 _ (branch p2 1 (branch p5 271 (branch p7 1 (branch p19 1 (branch p1429 1 stop))))) (by decide +kernel)
  have w196 : cover Decimal 196 196 :=
    fromTree 196 163 _ (branch p2 1 (branch p3 1 (branch p5 272 (branch p167 1 (branch p769 1 stop))))) (by decide +kernel)
  have w197 : cover Decimal 197 197 :=
    fromTree 197 164 _ (branch p2 1 (branch p3 1 (branch p5 274 (branch p13 1 (branch p3907 1 stop))))) (by decide +kernel)
  have w198 : cover Decimal 198 198 :=
    fromTree 198 165 _ (branch p2 1 (branch p5 276 (branch p60821 1 stop))) (by decide +kernel)
  have w199 : cover Decimal 199 199 :=
    fromTree 199 166 _ (branch p2 1 (branch p5 277 (branch p13 1 (branch p97 2 stop)))) (by decide +kernel)
  have w200 : cover Decimal 200 200 :=
    fromTree 200 167 _ (branch p2 1 (branch p5 278 (branch p223 1 (branch p1091 1 stop)))) (by decide +kernel)
  have w201 : cover Decimal 201 201 :=
    fromTree 201 167 _ (branch p2 1 (branch p3 1 (branch p5 279 (branch p7 2 (branch p3323 1 stop))))) (by decide +kernel)
  have w202 : cover Decimal 202 202 :=
    fromTree 202 168 _ (branch p2 1 (branch p3 1 (branch p5 281 (branch p64763 1 stop)))) (by decide +kernel)
  have w203 : cover Decimal 203 203 :=
    fromTree 203 169 _ (branch p2 1 (branch p5 282 (branch p37 1 (branch p61 1 (branch p173 1 stop))))) (by decide +kernel)
  have w204 : cover Decimal 204 204 :=
    fromTree 204 170 _ (branch p2 1 (branch p5 285 (branch p53 1 (branch p593 1 stop)))) (by decide +kernel)
  have w205 : cover Decimal 205 205 :=
    fromTree 205 171 _ (branch p2 1 (branch p5 286 (branch p7 1 (branch p17 1 (branch p523 1 stop))))) (by decide +kernel)
  have w206 : cover Decimal 206 206 :=
    fromTree 206 172 _ (branch p2 1 (branch p5 287 (branch p125737 1 stop))) (by decide +kernel)
  have w207 : cover Decimal 207 207 :=
    fromTree 207 172 _ (branch p2 1 (branch p5 288 (branch p7 1 (branch p107 1 (branch p337 1 stop))))) (by decide +kernel)
  have w208 : cover Decimal 208 208 :=
    fromTree 208 173 _ (branch p2 1 (branch p3 1 (branch p5 289 (branch p11 1 (branch p15073 1 stop))))) (by decide +kernel)
  have w209 : cover Decimal 209 209 :=
    fromTree 209 174 _ (branch p2 1 (branch p3 1 (branch p5 291 (branch p66467 1 stop)))) (by decide +kernel)
  exact (chain (chain (chain (chain w194 w195) (chain w196 w197)) (chain (chain w198 w199) (chain w200 w201))) (chain (chain (chain w202 w203) (chain w204 w205)) (chain (chain w206 w207) (chain w208 w209))))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private theorem chunk210 : cover Decimal 210 225 := by
  have p467 : Nat.Prime 467 := (complete 467 2 3 _ (branch p2 1 (branch p233 1 stop)) (by decide +kernel)).1
  have p557 : Nat.Prime 557 := (complete 557 2 3 _ (branch p2 2 (branch p139 1 stop)) (by decide +kernel)).1
  have p677 : Nat.Prime 677 := (complete 677 2 3 _ (branch p2 2 (branch p13 2 stop)) (by decide +kernel)).1
  have p1039 : Nat.Prime 1039 := (complete 1039 3 3 _ (branch p2 1 (branch p3 1 (branch p173 1 stop))) (by decide +kernel)).1
  have p12143 : Nat.Prime 12143 := (complete 12143 10 4 _ (branch p2 1 (branch p13 1 (branch p467 1 stop))) (by decide +kernel)).1
  have p22859 : Nat.Prime 22859 := (complete 22859 2 4 _ (branch p2 1 (branch p11 1 (branch p1039 1 stop))) (by decide +kernel)).1
  have p86143 : Nat.Prime 86143 := (complete 86143 3 5 _ (branch p2 1 (branch p3 1 (branch p7 2 (branch p293 1 stop)))) (by decide +kernel)).1
  have p104717 : Nat.Prime 104717 := (complete 104717 2 5 _ (branch p2 2 (branch p47 1 (branch p557 1 stop))) (by decide +kernel)).1
  have p260849 : Nat.Prime 260849 := (complete 260849 6 5 _ (branch p2 4 (branch p7 1 (branch p17 1 (branch p137 1 stop)))) (by decide +kernel)).1
  have p320293 : Nat.Prime 320293 := (complete 320293 11 5 _ (branch p2 2 (branch p3 2 (branch p7 1 (branch p31 1 (branch p41 1 stop))))) (by decide +kernel)).1
  have p420593 : Nat.Prime 420593 := (complete 420593 3 5 _ (branch p2 4 (branch p97 1 (branch p271 1 stop))) (by decide +kernel)).1
  have w210 : cover Decimal 210 210 :=
    fromTree 210 175 _ (branch p2 1 (branch p5 294 (branch p19 1 (branch p839 1 stop)))) (by decide +kernel)
  have w211 : cover Decimal 211 211 :=
    fromTree 211 176 _ (branch p2 1 (branch p5 294 (branch p7 1 (branch p22859 1 stop)))) (by decide +kernel)
  have w212 : cover Decimal 212 212 :=
    fromTree 212 177 _ (branch p2 1 (branch p5 295 (branch p320293 1 stop))) (by decide +kernel)
  have w213 : cover Decimal 213 213 :=
    fromTree 213 177 _ (branch p2 1 (branch p3 3 (branch p5 297 (branch p7 1 (branch p677 1 stop))))) (by decide +kernel)
  have w214 : cover Decimal 214 214 :=
    fromTree 214 178 _ (branch p2 1 (branch p3 1 (branch p5 298 (branch p86143 1 stop)))) (by decide +kernel)
  have w215 : cover Decimal 215 215 :=
    fromTree 215 179 _ (branch p2 1 (branch p5 300 (branch p104717 1 stop))) (by decide +kernel)
  have w216 : cover Decimal 216 216 :=
    fromTree 216 180 _ (branch p2 1 (branch p3 1 (branch p5 301 (branch p19 1 (branch p37 1 (branch p97 1 stop)))))) (by decide +kernel)
  have w217 : cover Decimal 217 217 :=
    fromTree 217 181 _ (branch p2 1 (branch p5 302 (branch p7 1 (branch p41 1 (branch p1423 1 stop))))) (by decide +kernel)
  have w218 : cover Decimal 218 218 :=
    fromTree 218 182 _ (branch p2 1 (branch p3 2 (branch p5 304 (branch p17 1 (branch p23 1 (branch p47 1 stop)))))) (by decide +kernel)
  have w219 : cover Decimal 219 219 :=
    fromTree 219 182 _ (branch p2 1 (branch p5 305 (branch p7 1 (branch p17 1 (branch p41 1 (branch p67 1 stop)))))) (by decide +kernel)
  have w220 : cover Decimal 220 220 :=
    fromTree 220 183 _ (branch p2 1 (branch p5 307 (branch p11 1 (branch p12143 1 stop)))) (by decide +kernel)
  have w221 : cover Decimal 221 221 :=
    fromTree 221 184 _ (branch p2 1 (branch p5 308 (branch p260849 1 stop))) (by decide +kernel)
  have w222 : cover Decimal 222 222 :=
    fromTree 222 185 _ (branch p2 1 (branch p5 312 (branch p37 1 (branch p113 1 stop)))) (by decide +kernel)
  have w223 : cover Decimal 223 223 :=
    fromTree 223 186 _ (branch p2 1 (branch p3 1 (branch p5 311 (branch p157 1 (branch p443 1 stop))))) (by decide +kernel)
  have w224 : cover Decimal 224 224 :=
    fromTree 224 187 _ (branch p2 1 (branch p5 312 (branch p420593 1 stop))) (by decide +kernel)
  have w225 : cover Decimal 225 225 :=
    fromTree 225 187 _ (branch p2 1 (branch p5 314 (branch p13 1 (branch p31 1 (branch p419 1 stop))))) (by decide +kernel)
  exact (chain (chain (chain (chain w210 w211) (chain w212 w213)) (chain (chain w214 w215) (chain w216 w217))) (chain (chain (chain w218 w219) (chain w220 w221)) (chain (chain w222 w223) (chain w224 w225))))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private theorem chunk226 : cover Decimal 226 241 := by
  have p269 : Nat.Prime 269 := (complete 269 2 3 _ (branch p2 2 (branch p67 1 stop)) (by decide +kernel)).1
  have p787 : Nat.Prime 787 := (complete 787 2 3 _ (branch p2 1 (branch p3 1 (branch p131 1 stop))) (by decide +kernel)).1
  have p2237 : Nat.Prime 2237 := (complete 2237 2 3 _ (branch p2 2 (branch p13 1 (branch p43 1 stop))) (by decide +kernel)).1
  have p15823 : Nat.Prime 15823 := (complete 15823 3 4 _ (branch p2 1 (branch p3 3 (branch p293 1 stop))) (by decide +kernel)).1
  have p16493 : Nat.Prime 16493 := (complete 16493 2 4 _ (branch p2 2 (branch p7 1 (branch p19 1 (branch p31 1 stop)))) (by decide +kernel)).1
  have p26839 : Nat.Prime 26839 := (complete 26839 3 4 _ (branch p2 1 (branch p3 3 (branch p7 1 (branch p71 1 stop)))) (by decide +kernel)).1
  have p26849 : Nat.Prime 26849 := (complete 26849 3 4 _ (branch p2 5 (branch p839 1 stop)) (by decide +kernel)).1
  have p35461 : Nat.Prime 35461 := (complete 35461 6 4 _ (branch p2 2 (branch p3 2 (branch p5 1 (branch p197 1 stop)))) (by decide +kernel)).1
  have p107357 : Nat.Prime 107357 := (complete 107357 2 5 _ (branch p2 2 (branch p26839 1 stop)) (by decide +kernel)).1
  have p179453 : Nat.Prime 179453 := (complete 179453 2 5 _ (branch p2 2 (branch p7 1 (branch p13 1 (branch p17 1 (branch p29 1 stop))))) (by decide +kernel)).1
  have p267581 : Nat.Prime 267581 := (complete 267581 3 5 _ (branch p2 2 (branch p5 1 (branch p17 1 (branch p787 1 stop)))) (by decide +kernel)).1
  have p439709 : Nat.Prime 439709 := (complete 439709 2 5 _ (branch p2 2 (branch p37 1 (branch p2971 1 stop))) (by decide +kernel)).1
  have w226 : cover Decimal 226 226 :=
    fromTree 226 188 _ (branch p2 1 (branch p5 315 (branch p257 1 (branch p1301 1 stop)))) (by decide +kernel)
  have w227 : cover Decimal 227 227 :=
    fromTree 227 189 _ (branch p2 1 (branch p5 318 (branch p26849 1 stop))) (by decide +kernel)
  have w228 : cover Decimal 228 228 :=
    fromTree 228 190 _ (branch p2 1 (branch p5 318 (branch p267581 1 stop))) (by decide +kernel)
  have w229 : cover Decimal 229 229 :=
    fromTree 229 191 _ (branch p2 1 (branch p5 320 (branch p107357 1 stop))) (by decide +kernel)
  have w230 : cover Decimal 230 230 :=
    fromTree 230 192 _ (branch p2 1 (branch p3 2 (branch p5 322 (branch p19 1 (branch p251 1 stop))))) (by decide +kernel)
  have w231 : cover Decimal 231 231 :=
    fromTree 231 192 _ (branch p2 1 (branch p3 3 (branch p5 322 (branch p15823 1 stop)))) (by decide +kernel)
  have w232 : cover Decimal 232 232 :=
    fromTree 232 193 _ (branch p2 1 (branch p5 324 (branch p179453 1 stop))) (by decide +kernel)
  have w233 : cover Decimal 233 233 :=
    fromTree 233 194 _ (branch p2 1 (branch p3 1 (branch p5 325 (branch p7 1 (branch p16493 1 stop))))) (by decide +kernel)
  have w234 : cover Decimal 234 234 :=
    fromTree 234 195 _ (branch p2 1 (branch p5 328 (branch p131 1 (branch p223 1 stop)))) (by decide +kernel)
  have w235 : cover Decimal 235 235 :=
    fromTree 235 196 _ (branch p2 1 (branch p5 329 (branch p131 1 (branch p419 1 stop)))) (by decide +kernel)
  have w236 : cover Decimal 236 236 :=
    fromTree 236 196 _ (branch p2 1 (branch p5 330 (branch p7 2 (branch p2237 1 stop)))) (by decide +kernel)
  have w237 : cover Decimal 237 237 :=
    fromTree 237 197 _ (branch p2 1 (branch p3 1 (branch p5 333 (branch p11 1 (branch p269 1 stop))))) (by decide +kernel)
  have w238 : cover Decimal 238 238 :=
    fromTree 238 198 _ (branch p2 1 (branch p5 332 (branch p439709 1 stop))) (by decide +kernel)
  have w239 : cover Decimal 239 239 :=
    fromTree 239 199 _ (branch p2 1 (branch p5 335 (branch p35461 1 stop))) (by decide +kernel)
  have w240 : cover Decimal 240 240 :=
    fromTree 240 200 _ (branch p2 1 (branch p5 335 (branch p7 1 (branch p17 1 (branch p2963 1 stop))))) (by decide +kernel)
  have w241 : cover Decimal 241 241 :=
    fromTree 241 201 _ (branch p2 1 (branch p5 337 (branch p13 2 (branch p829 1 stop)))) (by decide +kernel)
  exact (chain (chain (chain (chain w226 w227) (chain w228 w229)) (chain (chain w230 w231) (chain w232 w233))) (chain (chain (chain w234 w235) (chain w236 w237)) (chain (chain w238 w239) (chain w240 w241))))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private theorem chunk242 : cover Decimal 242 257 := by
  have p389 : Nat.Prime 389 := (complete 389 2 3 _ (branch p2 2 (branch p97 1 stop)) (by decide +kernel)).1
  have p727 : Nat.Prime 727 := (complete 727 5 3 _ (branch p2 1 (branch p3 1 (branch p11 2 stop))) (by decide +kernel)).1
  have p821 : Nat.Prime 821 := (complete 821 2 3 _ (branch p2 2 (branch p5 1 (branch p41 1 stop))) (by decide +kernel)).1
  have p857 : Nat.Prime 857 := (complete 857 3 3 _ (branch p2 3 (branch p107 1 stop)) (by decide +kernel)).1
  have p1861 : Nat.Prime 1861 := (complete 1861 2 3 _ (branch p2 2 (branch p3 1 (branch p5 1 (branch p31 1 stop)))) (by decide +kernel)).1
  have p3727 : Nat.Prime 3727 := (complete 3727 3 3 _ (branch p2 1 (branch p3 4 (branch p23 1 stop))) (by decide +kernel)).1
  have p3929 : Nat.Prime 3929 := (complete 3929 3 3 _ (branch p2 3 (branch p491 1 stop)) (by decide +kernel)).1
  have p4363 : Nat.Prime 4363 := (complete 4363 2 4 _ (branch p2 1 (branch p3 1 (branch p727 1 stop))) (by decide +kernel)).1
  have p7589 : Nat.Prime 7589 := (complete 7589 2 4 _ (branch p2 2 (branch p7 1 (branch p271 1 stop))) (by decide +kernel)).1
  have p8969 : Nat.Prime 8969 := (complete 8969 3 4 _ (branch p2 3 (branch p19 1 (branch p59 1 stop))) (by decide +kernel)).1
  have p56501 : Nat.Prime 56501 := (complete 56501 3 4 _ (branch p2 2 (branch p5 3 (branch p113 1 stop))) (by decide +kernel)).1
  have p116657 : Nat.Prime 116657 := (complete 116657 3 5 _ (branch p2 4 (branch p23 1 (branch p317 1 stop))) (by decide +kernel)).1
  have p180497 : Nat.Prime 180497 := (complete 180497 3 5 _ (branch p2 4 (branch p29 1 (branch p389 1 stop))) (by decide +kernel)).1
  have p230833 : Nat.Prime 230833 := (complete 230833 5 5 _ (branch p2 4 (branch p3 2 (branch p7 1 (branch p229 1 stop)))) (by decide +kernel)).1
  have p294809 : Nat.Prime 294809 := (complete 294809 3 5 _ (branch p2 3 (branch p43 1 (branch p857 1 stop))) (by decide +kernel)).1
  have p452009 : Nat.Prime 452009 := (complete 452009 3 5 _ (branch p2 3 (branch p56501 1 stop)) (by decide +kernel)).1
  have w242 : cover Decimal 242 242 :=
    fromTree 242 201 _ (branch p2 1 (branch p5 338 (branch p37 1 (branch p7589 1 stop)))) (by decide +kernel)
  have w243 : cover Decimal 243 243 :=
    fromTree 243 202 _ (branch p2 1 (branch p3 1 (branch p5 340 (branch p11 1 (branch p19 1 (branch p179 1 stop)))))) (by decide +kernel)
  have w244 : cover Decimal 244 244 :=
    fromTree 244 203 _ (branch p2 1 (branch p5 341 (branch p11 2 (branch p1861 1 stop)))) (by decide +kernel)
  have w245 : cover Decimal 245 245 :=
    fromTree 245 204 _ (branch p2 1 (branch p5 342 (branch p452009 1 stop))) (by decide +kernel)
  have w246 : cover Decimal 246 246 :=
    fromTree 246 205 _ (branch p2 1 (branch p5 344 (branch p180497 1 stop))) (by decide +kernel)
  have w247 : cover Decimal 247 247 :=
    fromTree 247 206 _ (branch p2 1 (branch p5 345 (branch p17 1 (branch p43 1 (branch p491 1 stop))))) (by decide +kernel)
  have w248 : cover Decimal 248 248 :=
    fromTree 248 206 _ (branch p2 1 (branch p3 1 (branch p5 347 (branch p13 1 (branch p3727 1 stop))))) (by decide +kernel)
  have w249 : cover Decimal 249 249 :=
    fromTree 249 207 _ (branch p2 1 (branch p5 348 (branch p73 1 (branch p3929 1 stop)))) (by decide +kernel)
  have w250 : cover Decimal 250 250 :=
    fromTree 250 208 _ (branch p2 1 (branch p5 350 (branch p116657 1 stop))) (by decide +kernel)
  have w251 : cover Decimal 251 251 :=
    fromTree 251 209 _ (branch p2 1 (branch p5 351 (branch p230833 1 stop))) (by decide +kernel)
  have w252 : cover Decimal 252 252 :=
    fromTree 252 210 _ (branch p2 1 (branch p3 1 (branch p5 352 (branch p11 1 (branch p17 1 (branch p821 1 stop)))))) (by decide +kernel)
  have w253 : cover Decimal 253 253 :=
    fromTree 253 211 _ (branch p2 1 (branch p5 354 (branch p23 1 (branch p47 1 (branch p173 1 stop))))) (by decide +kernel)
  have w254 : cover Decimal 254 254 :=
    fromTree 254 211 _ (branch p2 1 (branch p5 355 (branch p41 1 (branch p8969 1 stop)))) (by decide +kernel)
  have w255 : cover Decimal 255 255 :=
    fromTree 255 212 _ (branch p2 1 (branch p5 357 (branch p29 1 (branch p37 1 (branch p137 1 stop))))) (by decide +kernel)
  have w256 : cover Decimal 256 256 :=
    fromTree 256 213 _ (branch p2 1 (branch p5 358 (branch p294809 1 stop))) (by decide +kernel)
  have w257 : cover Decimal 257 257 :=
    fromTree 257 214 _ (branch p2 1 (branch p3 3 (branch p5 360 (branch p4363 1 stop)))) (by decide +kernel)
  exact (chain (chain (chain (chain w242 w243) (chain w244 w245)) (chain (chain w246 w247) (chain w248 w249))) (chain (chain (chain w250 w251) (chain w252 w253)) (chain (chain w254 w255) (chain w256 w257))))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private theorem chunk258 : cover Decimal 258 273 := by
  have p401 : Nat.Prime 401 := (complete 401 3 3 _ (branch p2 4 (branch p5 2 stop)) (by decide +kernel)).1
  have p487 : Nat.Prime 487 := (complete 487 3 3 _ (branch p2 1 (branch p3 5 stop)) (by decide +kernel)).1
  have p2477 : Nat.Prime 2477 := (complete 2477 2 3 _ (branch p2 2 (branch p619 1 stop)) (by decide +kernel)).1
  have p3019 : Nat.Prime 3019 := (complete 3019 2 3 _ (branch p2 1 (branch p3 1 (branch p503 1 stop))) (by decide +kernel)).1
  have p3209 : Nat.Prime 3209 := (complete 3209 3 3 _ (branch p2 3 (branch p401 1 stop)) (by decide +kernel)).1
  have p3581 : Nat.Prime 3581 := (complete 3581 2 3 _ (branch p2 2 (branch p5 1 (branch p179 1 stop))) (by decide +kernel)).1
  have p3989 : Nat.Prime 3989 := (complete 3989 2 3 _ (branch p2 2 (branch p997 1 stop)) (by decide +kernel)).1
  have p21017 : Nat.Prime 21017 := (complete 21017 3 4 _ (branch p2 3 (branch p37 1 (branch p71 1 stop))) (by decide +kernel)).1
  have p25673 : Nat.Prime 25673 := (complete 25673 3 4 _ (branch p2 3 (branch p3209 1 stop)) (by decide +kernel)).1
  have p51347 : Nat.Prime 51347 := (complete 51347 2 4 _ (branch p2 1 (branch p25673 1 stop)) (by decide +kernel)).1
  have p64187 : Nat.Prime 64187 := (complete 64187 2 4 _ (branch p2 1 (branch p67 1 (branch p479 1 stop))) (by decide +kernel)).1
  have p151189 : Nat.Prime 151189 := (complete 151189 2 5 _ (branch p2 2 (branch p3 1 (branch p43 1 (branch p293 1 stop)))) (by decide +kernel)).1
  have p301901 : Nat.Prime 301901 := (complete 301901 2 5 _ (branch p2 2 (branch p5 2 (branch p3019 1 stop))) (by decide +kernel)).1
  have p376837 : Nat.Prime 376837 := (complete 376837 2 5 _ (branch p2 2 (branch p3 1 (branch p31 1 (branch p1013 1 stop)))) (by decide +kernel)).1
  have w258 : cover Decimal 258 258 :=
    fromTree 258 215 _ (branch p2 1 (branch p3 1 (branch p5 361 (branch p7 1 (branch p11 1 (branch p13 1 (branch p79 1 stop))))))) (by decide +kernel)
  have w259 : cover Decimal 259 259 :=
    fromTree 259 216 _ (branch p2 1 (branch p3 1 (branch p5 363 (branch p11 1 (branch p13 2 (branch p17 1 stop)))))) (by decide +kernel)
  have w260 : cover Decimal 260 260 :=
    fromTree 260 216 _ (branch p2 1 (branch p3 2 (branch p5 364 (branch p21017 1 stop)))) (by decide +kernel)
  have w261 : cover Decimal 261 261 :=
    fromTree 261 217 _ (branch p2 1 (branch p5 365 (branch p376837 1 stop))) (by decide +kernel)
  have w262 : cover Decimal 262 262 :=
    fromTree 262 218 _ (branch p2 1 (branch p5 367 (branch p151189 1 stop))) (by decide +kernel)
  have w263 : cover Decimal 263 263 :=
    fromTree 263 219 _ (branch p2 1 (branch p5 368 (branch p301901 1 stop))) (by decide +kernel)
  have w264 : cover Decimal 264 264 :=
    fromTree 264 220 _ (branch p2 1 (branch p5 370 (branch p7 2 (branch p2477 1 stop)))) (by decide +kernel)
  have w265 : cover Decimal 265 265 :=
    fromTree 265 221 _ (branch p2 1 (branch p5 371 (branch p479 1 (branch p503 1 stop)))) (by decide +kernel)
  have w266 : cover Decimal 266 266 :=
    fromTree 266 221 _ (branch p2 1 (branch p5 372 (branch p11 2 (branch p3989 1 stop)))) (by decide +kernel)
  have w267 : cover Decimal 267 267 :=
    fromTree 267 222 _ (branch p2 1 (branch p3 1 (branch p5 374 (branch p64187 1 stop)))) (by decide +kernel)
  have w268 : cover Decimal 268 268 :=
    fromTree 268 223 _ (branch p2 1 (branch p5 375 (branch p149 1 (branch p2621 1 stop)))) (by decide +kernel)
  have w269 : cover Decimal 269 269 :=
    fromTree 269 224 _ (branch p2 1 (branch p3 1 (branch p5 377 (branch p51347 1 stop)))) (by decide +kernel)
  have w270 : cover Decimal 270 270 :=
    fromTree 270 225 _ (branch p2 1 (branch p3 2 (branch p5 378 (branch p11 1 (branch p53 1 (branch p59 1 stop)))))) (by decide +kernel)
  have w271 : cover Decimal 271 271 :=
    fromTree 271 226 _ (branch p2 1 (branch p3 1 (branch p5 381 (branch p17 1 (branch p487 1 stop))))) (by decide +kernel)
  have w272 : cover Decimal 272 272 :=
    fromTree 272 226 _ (branch p2 1 (branch p3 1 (branch p5 381 (branch p23 1 (branch p3581 1 stop))))) (by decide +kernel)
  have w273 : cover Decimal 273 273 :=
    fromTree 273 227 _ (branch p2 1 (branch p5 383 (branch p13 1 (branch p71 1 (branch p107 1 stop))))) (by decide +kernel)
  exact (chain (chain (chain (chain w258 w259) (chain w260 w261)) (chain (chain w262 w263) (chain w264 w265))) (chain (chain (chain w266 w267) (chain w268 w269)) (chain (chain w270 w271) (chain w272 w273))))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private theorem chunk274 : cover Decimal 274 289 := by
  have p2069 : Nat.Prime 2069 := (complete 2069 2 3 _ (branch p2 2 (branch p11 1 (branch p47 1 stop))) (by decide +kernel)).1
  have p3559 : Nat.Prime 3559 := (complete 3559 3 3 _ (branch p2 1 (branch p3 1 (branch p593 1 stop))) (by decide +kernel)).1
  have p29531 : Nat.Prime 29531 := (complete 29531 2 4 _ (branch p2 1 (branch p5 1 (branch p2953 1 stop))) (by decide +kernel)).1
  have p34607 : Nat.Prime 34607 := (complete 34607 10 4 _ (branch p2 1 (branch p11 3 (branch p13 1 stop))) (by decide +kernel)).1
  have p45061 : Nat.Prime 45061 := (complete 45061 2 4 _ (branch p2 2 (branch p3 1 (branch p5 1 (branch p751 1 stop)))) (by decide +kernel)).1
  have p129341 : Nat.Prime 129341 := (complete 129341 2 5 _ (branch p2 2 (branch p5 1 (branch p29 1 (branch p223 1 stop)))) (by decide +kernel)).1
  have p160441 : Nat.Prime 160441 := (complete 160441 11 5 _ (branch p2 3 (branch p3 1 (branch p5 1 (branch p7 1 (branch p191 1 stop))))) (by decide +kernel)).1
  have p252193 : Nat.Prime 252193 := (complete 252193 11 5 _ (branch p2 5 (branch p3 1 (branch p37 1 (branch p71 1 stop)))) (by decide +kernel)).1
  have p315701 : Nat.Prime 315701 := (complete 315701 2 5 _ (branch p2 2 (branch p5 2 (branch p7 1 (branch p11 1 (branch p41 1 stop))))) (by decide +kernel)).1
  have w274 : cover Decimal 274 274 :=
    fromTree 274 228 _ (branch p2 1 (branch p5 384 (branch p197 1 (branch p1021 1 stop)))) (by decide +kernel)
  have w275 : cover Decimal 275 275 :=
    fromTree 275 229 _ (branch p2 1 (branch p3 1 (branch p5 385 (branch p37 1 (branch p3559 1 stop))))) (by decide +kernel)
  have w276 : cover Decimal 276 276 :=
    fromTree 276 230 _ (branch p2 1 (branch p5 387 (branch p160441 1 stop))) (by decide +kernel)
  have w277 : cover Decimal 277 277 :=
    fromTree 277 231 _ (branch p2 1 (branch p5 388 (branch p315701 1 stop))) (by decide +kernel)
  have w278 : cover Decimal 278 278 :=
    fromTree 278 231 _ (branch p2 1 (branch p5 390 (branch p251 1 (branch p523 1 stop)))) (by decide +kernel)
  have w279 : cover Decimal 279 279 :=
    fromTree 279 232 _ (branch p2 1 (branch p5 391 (branch p252193 1 stop))) (by decide +kernel)
  have w280 : cover Decimal 280 280 :=
    fromTree 280 233 _ (branch p2 1 (branch p3 1 (branch p5 394 (branch p23 1 (branch p293 1 stop))))) (by decide +kernel)
  have w281 : cover Decimal 281 281 :=
    fromTree 281 234 _ (branch p2 1 (branch p3 1 (branch p5 394 (branch p68239 1 stop)))) (by decide +kernel)
  have w282 : cover Decimal 282 282 :=
    fromTree 282 235 _ (branch p2 1 (branch p3 2 (branch p5 395 (branch p45061 1 stop)))) (by decide +kernel)
  have w283 : cover Decimal 283 283 :=
    fromTree 283 236 _ (branch p2 1 (branch p5 397 (branch p7 1 (branch p11 1 (branch p2129 1 stop))))) (by decide +kernel)
  have w284 : cover Decimal 284 284 :=
    fromTree 284 236 _ (branch p2 1 (branch p5 398 (branch p157 1 (branch p2069 1 stop)))) (by decide +kernel)
  have w285 : cover Decimal 285 285 :=
    fromTree 285 237 _ (branch p2 1 (branch p5 400 (branch p129341 1 stop))) (by decide +kernel)
  have w286 : cover Decimal 286 286 :=
    fromTree 286 238 _ (branch p2 1 (branch p3 1 (branch p5 401 (branch p11 1 (branch p53 1 (branch p149 1 stop)))))) (by decide +kernel)
  have w287 : cover Decimal 287 287 :=
    fromTree 287 239 _ (branch p2 1 (branch p3 1 (branch p5 403 (branch p34607 1 stop)))) (by decide +kernel)
  have w288 : cover Decimal 288 288 :=
    fromTree 288 240 _ (branch p2 1 (branch p5 404 (branch p7 1 (branch p29531 1 stop)))) (by decide +kernel)
  have w289 : cover Decimal 289 289 :=
    fromTree 289 241 _ (branch p2 1 (branch p3 1 (branch p5 405 (branch p67 1 (branch p2069 1 stop))))) (by decide +kernel)
  exact (chain (chain (chain (chain w274 w275) (chain w276 w277)) (chain (chain w278 w279) (chain w280 w281))) (chain (chain (chain w282 w283) (chain w284 w285)) (chain (chain w286 w287) (chain w288 w289))))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private theorem chunk290 : cover Decimal 290 305 := by
  have p353 : Nat.Prime 353 := (complete 353 3 3 _ (branch p2 5 (branch p11 1 stop)) (by decide +kernel)).1
  have p2213 : Nat.Prime 2213 := (complete 2213 2 3 _ (branch p2 2 (branch p7 1 (branch p79 1 stop))) (by decide +kernel)).1
  have p2417 : Nat.Prime 2417 := (complete 2417 3 3 _ (branch p2 4 (branch p151 1 stop)) (by decide +kernel)).1
  have p4021 : Nat.Prime 4021 := (complete 4021 2 3 _ (branch p2 2 (branch p3 1 (branch p5 1 (branch p67 1 stop)))) (by decide +kernel)).1
  have p4409 : Nat.Prime 4409 := (complete 4409 3 4 _ (branch p2 3 (branch p19 1 (branch p29 1 stop))) (by decide +kernel)).1
  have p4603 : Nat.Prime 4603 := (complete 4603 2 4 _ (branch p2 1 (branch p3 1 (branch p13 1 (branch p59 1 stop)))) (by decide +kernel)).1
  have p5741 : Nat.Prime 5741 := (complete 5741 2 4 _ (branch p2 2 (branch p5 1 (branch p7 1 (branch p41 1 stop)))) (by decide +kernel)).1
  have p6793 : Nat.Prime 6793 := (complete 6793 10 4 _ (branch p2 3 (branch p3 1 (branch p283 1 stop))) (by decide +kernel)).1
  have p11783 : Nat.Prime 11783 := (complete 11783 5 4 _ (branch p2 1 (branch p43 1 (branch p137 1 stop))) (by decide +kernel)).1
  have p18413 : Nat.Prime 18413 := (complete 18413 2 4 _ (branch p2 2 (branch p4603 1 stop)) (by decide +kernel)).1
  have p48341 : Nat.Prime 48341 := (complete 48341 3 4 _ (branch p2 2 (branch p5 1 (branch p2417 1 stop))) (by decide +kernel)).1
  have p72379 : Nat.Prime 72379 := (complete 72379 2 5 _ (branch p2 1 (branch p3 2 (branch p4021 1 stop))) (by decide +kernel)).1
  have p105817 : Nat.Prime 105817 := (complete 105817 5 5 _ (branch p2 3 (branch p3 1 (branch p4409 1 stop))) (by decide +kernel)).1
  have p273061 : Nat.Prime 273061 := (complete 273061 2 5 _ (branch p2 2 (branch p3 2 (branch p5 1 (branch p37 1 (branch p41 1 stop))))) (by decide +kernel)).1
  have p423097 : Nat.Prime 423097 := (complete 423097 7 5 _ (branch p2 3 (branch p3 1 (branch p17 2 (branch p61 1 stop)))) (by decide +kernel)).1
  have w290 : cover Decimal 290 290 :=
    fromTree 290 241 _ (branch p2 1 (branch p3 2 (branch p5 407 (branch p18413 1 stop)))) (by decide +kernel)
  have w291 : cover Decimal 291 291 :=
    fromTree 291 242 _ (branch p2 1 (branch p5 408 (branch p311 1 (branch p1063 1 stop)))) (by decide +kernel)
  have w292 : cover Decimal 292 292 :=
    fromTree 292 243 _ (branch p2 1 (branch p5 410 (branch p331 1 (branch p419 1 stop)))) (by decide +kernel)
  have w293 : cover Decimal 293 293 :=
    fromTree 293 244 _ (branch p2 1 (branch p5 411 (branch p273061 1 stop))) (by decide +kernel)
  have w294 : cover Decimal 294 294 :=
    fromTree 294 245 _ (branch p2 1 (branch p5 413 (branch p105817 1 stop))) (by decide +kernel)
  have w295 : cover Decimal 295 295 :=
    fromTree 295 245 _ (branch p2 1 (branch p5 415 (branch p71 1 (branch p599 1 stop)))) (by decide +kernel)
  have w296 : cover Decimal 296 296 :=
    fromTree 296 246 _ (branch p2 1 (branch p5 415 (branch p423097 1 stop))) (by decide +kernel)
  have w297 : cover Decimal 297 297 :=
    fromTree 297 247 _ (branch p2 1 (branch p5 419 (branch p6793 1 stop))) (by decide +kernel)
  have w298 : cover Decimal 298 298 :=
    fromTree 298 248 _ (branch p2 1 (branch p3 2 (branch p5 418 (branch p17 1 (branch p2213 1 stop))))) (by decide +kernel)
  have w299 : cover Decimal 299 299 :=
    fromTree 299 249 _ (branch p2 1 (branch p5 422 (branch p5741 1 stop))) (by decide +kernel)
  have w300 : cover Decimal 300 300 :=
    fromTree 300 250 _ (branch p2 1 (branch p5 421 (branch p23 1 (branch p11783 1 stop)))) (by decide +kernel)
  have w301 : cover Decimal 301 301 :=
    fromTree 301 250 _ (branch p2 1 (branch p3 1 (branch p5 424 (branch p43 1 (branch p173 1 stop))))) (by decide +kernel)
  have w302 : cover Decimal 302 302 :=
    fromTree 302 251 _ (branch p2 1 (branch p3 1 (branch p5 424 (branch p72379 1 stop)))) (by decide +kernel)
  have w303 : cover Decimal 303 303 :=
    fromTree 303 252 _ (branch p2 1 (branch p3 2 (branch p5 425 (branch p48341 1 stop)))) (by decide +kernel)
  have w304 : cover Decimal 304 304 :=
    fromTree 304 253 _ (branch p2 1 (branch p5 427 (branch p7 1 (branch p71 1 (branch p353 1 stop))))) (by decide +kernel)
  have w305 : cover Decimal 305 305 :=
    fromTree 305 254 _ (branch p2 1 (branch p3 1 (branch p5 428 (branch p43 1 (branch p2749 1 stop))))) (by decide +kernel)
  exact (chain (chain (chain (chain w290 w291) (chain w292 w293)) (chain (chain w294 w295) (chain w296 w297))) (chain (chain (chain w298 w299) (chain w300 w301)) (chain (chain w302 w303) (chain w304 w305))))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private theorem chunk306 : cover Decimal 306 321 := by
  have p457 : Nat.Prime 457 := (complete 457 13 3 _ (branch p2 3 (branch p3 1 (branch p19 1 stop))) (by decide +kernel)).1
  have p587 : Nat.Prime 587 := (complete 587 2 3 _ (branch p2 1 (branch p293 1 stop)) (by decide +kernel)).1
  have p2111 : Nat.Prime 2111 := (complete 2111 7 3 _ (branch p2 1 (branch p5 1 (branch p211 1 stop))) (by decide +kernel)).1
  have p3433 : Nat.Prime 3433 := (complete 3433 5 3 _ (branch p2 3 (branch p3 1 (branch p11 1 (branch p13 1 stop)))) (by decide +kernel)).1
  have p4349 : Nat.Prime 4349 := (complete 4349 2 4 _ (branch p2 2 (branch p1087 1 stop)) (by decide +kernel)).1
  have p8699 : Nat.Prime 8699 := (complete 8699 2 4 _ (branch p2 1 (branch p4349 1 stop)) (by decide +kernel)).1
  have p18503 : Nat.Prime 18503 := (complete 18503 5 4 _ (branch p2 1 (branch p11 1 (branch p29 2 stop))) (by decide +kernel)).1
  have p22381 : Nat.Prime 22381 := (complete 22381 10 4 _ (branch p2 2 (branch p3 1 (branch p5 1 (branch p373 1 stop)))) (by decide +kernel)).1
  have p60887 : Nat.Prime 60887 := (complete 60887 7 4 _ (branch p2 1 (branch p7 1 (branch p4349 1 stop))) (by decide +kernel)).1
  have w306 : cover Decimal 306 306 :=
    fromTree 306 255 _ (branch p2 1 (branch p5 430 (branch p317 1 (branch p457 1 stop)))) (by decide +kernel)
  have w307 : cover Decimal 307 307 :=
    fromTree 307 255 _ (branch p2 1 (branch p3 1 (branch p5 432 (branch p18503 1 stop)))) (by decide +kernel)
  have w308 : cover Decimal 308 308 :=
    fromTree 308 256 _ (branch p2 1 (branch p5 433 (branch p311 1 (branch p359 1 stop)))) (by decide +kernel)
  have w309 : cover Decimal 309 309 :=
    fromTree 309 257 _ (branch p2 1 (branch p3 1 (branch p5 434 (branch p163 1 (branch p457 1 stop))))) (by decide +kernel)
  have w310 : cover Decimal 310 310 :=
    fromTree 310 258 _ (branch p2 1 (branch p3 1 (branch p5 435 (branch p17 1 (branch p8699 1 stop))))) (by decide +kernel)
  have w311 : cover Decimal 311 311 :=
    fromTree 311 259 _ (branch p2 1 (branch p3 1 (branch p5 437 (branch p47 1 (branch p1301 1 stop))))) (by decide +kernel)
  have w312 : cover Decimal 312 312 :=
    fromTree 312 260 _ (branch p2 1 (branch p3 1 (branch p5 439 (branch p7 1 (branch p3433 1 stop))))) (by decide +kernel)
  have w313 : cover Decimal 313 313 :=
    fromTree 313 260 _ (branch p2 1 (branch p5 441 (branch p29 1 (branch p1013 1 stop)))) (by decide +kernel)
  have w314 : cover Decimal 314 314 :=
    fromTree 314 261 _ (branch p2 1 (branch p3 3 (branch p5 442 (branch p2111 1 stop)))) (by decide +kernel)
  have w315 : cover Decimal 315 315 :=
    fromTree 315 262 _ (branch p2 1 (branch p5 443 (branch p59 1 (branch p1931 1 stop)))) (by decide +kernel)
  have w316 : cover Decimal 316 316 :=
    fromTree 316 263 _ (branch p2 1 (branch p5 444 (branch p17 1 (branch p23 1 (branch p587 1 stop))))) (by decide +kernel)
  have w317 : cover Decimal 317 317 :=
    fromTree 317 264 _ (branch p2 1 (branch p3 1 (branch p5 445 (branch p7 2 (branch p11 1 (branch p281 1 stop)))))) (by decide +kernel)
  have w318 : cover Decimal 318 318 :=
    fromTree 318 265 _ (branch p2 1 (branch p3 1 (branch p5 447 (branch p60887 1 stop)))) (by decide +kernel)
  have w319 : cover Decimal 319 319 :=
    fromTree 319 265 _ (branch p2 1 (branch p5 448 (branch p17 1 (branch p79 1 (branch p271 1 stop))))) (by decide +kernel)
  have w320 : cover Decimal 320 320 :=
    fromTree 320 266 _ (branch p2 1 (branch p3 1 (branch p5 450 (branch p47 1 (branch p1049 1 stop))))) (by decide +kernel)
  have w321 : cover Decimal 321 321 :=
    fromTree 321 267 _ (branch p2 1 (branch p5 451 (branch p13 1 (branch p22381 1 stop)))) (by decide +kernel)
  exact (chain (chain (chain (chain w306 w307) (chain w308 w309)) (chain (chain w310 w311) (chain w312 w313))) (chain (chain (chain w314 w315) (chain w316 w317)) (chain (chain w318 w319) (chain w320 w321))))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private theorem chunk322 : cover Decimal 322 337 := by
  have p983 : Nat.Prime 983 := (complete 983 5 3 _ (branch p2 1 (branch p491 1 stop)) (by decide +kernel)).1
  have p1709 : Nat.Prime 1709 := (complete 1709 3 3 _ (branch p2 2 (branch p7 1 (branch p61 1 stop))) (by decide +kernel)).1
  have p1831 : Nat.Prime 1831 := (complete 1831 3 3 _ (branch p2 1 (branch p3 1 (branch p5 1 (branch p61 1 stop)))) (by decide +kernel)).1
  have p2141 : Nat.Prime 2141 := (complete 2141 2 3 _ (branch p2 2 (branch p5 1 (branch p107 1 stop))) (by decide +kernel)).1
  have p3529 : Nat.Prime 3529 := (complete 3529 17 3 _ (branch p2 3 (branch p3 2 (branch p7 2 stop))) (by decide +kernel)).1
  have p4423 : Nat.Prime 4423 := (complete 4423 3 4 _ (branch p2 1 (branch p3 1 (branch p11 1 (branch p67 1 stop)))) (by decide +kernel)).1
  have p26647 : Nat.Prime 26647 := (complete 26647 3 4 _ (branch p2 1 (branch p3 1 (branch p4441 1 stop))) (by decide +kernel)).1
  have p34183 : Nat.Prime 34183 := (complete 34183 3 4 _ (branch p2 1 (branch p3 4 (branch p211 1 stop))) (by decide +kernel)).1
  have p40283 : Nat.Prime 40283 := (complete 40283 2 4 _ (branch p2 1 (branch p11 1 (branch p1831 1 stop))) (by decide +kernel)).1
  have p155119 : Nat.Prime 155119 := (complete 155119 3 5 _ (branch p2 1 (branch p3 1 (branch p103 1 (branch p251 1 stop)))) (by decide +kernel)).1
  have p236573 : Nat.Prime 236573 := (complete 236573 2 5 _ (branch p2 2 (branch p7 2 (branch p17 1 (branch p71 1 stop)))) (by decide +kernel)).1
  have w322 : cover Decimal 322 322 :=
    fromTree 322 268 _ (branch p2 1 (branch p3 3 (branch p5 453 (branch p7 1 (branch p11 1 (branch p59 1 stop)))))) (by decide +kernel)
  have w323 : cover Decimal 323 323 :=
    fromTree 323 269 _ (branch p2 1 (branch p5 454 (branch p236573 1 stop))) (by decide +kernel)
  have w324 : cover Decimal 324 324 :=
    fromTree 324 270 _ (branch p2 1 (branch p3 1 (branch p5 455 (branch p155119 1 stop)))) (by decide +kernel)
  have w325 : cover Decimal 325 325 :=
    fromTree 325 270 _ (branch p2 1 (branch p5 457 (branch p7 1 (branch p26647 1 stop)))) (by decide +kernel)
  have w326 : cover Decimal 326 326 :=
    fromTree 326 271 _ (branch p2 1 (branch p5 458 (branch p11 1 (branch p34183 1 stop)))) (by decide +kernel)
  have w327 : cover Decimal 327 327 :=
    fromTree 327 272 _ (branch p2 1 (branch p5 461 (branch p7 1 (branch p4423 1 stop)))) (by decide +kernel)
  have w328 : cover Decimal 328 328 :=
    fromTree 328 273 _ (branch p2 1 (branch p3 1 (branch p5 461 (branch p101 1 (branch p983 1 stop))))) (by decide +kernel)
  have w329 : cover Decimal 329 329 :=
    fromTree 329 274 _ (branch p2 1 (branch p3 1 (branch p5 463 (branch p40283 1 stop)))) (by decide +kernel)
  have w330 : cover Decimal 330 330 :=
    fromTree 330 275 _ (branch p2 1 (branch p5 465 (branch p13 1 (branch p61 2 stop)))) (by decide +kernel)
  have w331 : cover Decimal 331 331 :=
    fromTree 331 275 _ (branch p2 1 (branch p5 465 (branch p7 1 (branch p68239 1 stop)))) (by decide +kernel)
  have w332 : cover Decimal 332 332 :=
    fromTree 332 276 _ (branch p2 1 (branch p5 467 (branch p13 1 (branch p61 1 (branch p241 1 stop))))) (by decide +kernel)
  have w333 : cover Decimal 333 333 :=
    fromTree 333 277 _ (branch p2 1 (branch p3 2 (branch p5 470 (branch p1709 1 stop)))) (by decide +kernel)
  have w334 : cover Decimal 334 334 :=
    fromTree 334 278 _ (branch p2 1 (branch p3 2 (branch p5 471 (branch p3529 1 stop)))) (by decide +kernel)
  have w335 : cover Decimal 335 335 :=
    fromTree 335 279 _ (branch p2 1 (branch p5 472 (branch p17 1 (branch p37 1 (branch p97 1 stop))))) (by decide +kernel)
  have w336 : cover Decimal 336 336 :=
    fromTree 336 280 _ (branch p2 1 (branch p3 1 (branch p5 473 (branch p19 1 (branch p2141 1 stop))))) (by decide +kernel)
  have w337 : cover Decimal 337 337 :=
    fromTree 337 280 _ (branch p2 1 (branch p5 474 (branch p11 1 (branch p13 1 (branch p29 1 (branch p59 1 stop)))))) (by decide +kernel)
  exact (chain (chain (chain (chain w322 w323) (chain w324 w325)) (chain (chain w326 w327) (chain w328 w329))) (chain (chain (chain w330 w331) (chain w332 w333)) (chain (chain w334 w335) (chain w336 w337))))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private theorem chunk338 : cover Decimal 338 353 := by
  have p521 : Nat.Prime 521 := (complete 521 3 3 _ (branch p2 3 (branch p5 1 (branch p13 1 stop))) (by decide +kernel)).1
  have p1187 : Nat.Prime 1187 := (complete 1187 2 3 _ (branch p2 1 (branch p593 1 stop)) (by decide +kernel)).1
  have p1259 : Nat.Prime 1259 := (complete 1259 2 3 _ (branch p2 1 (branch p17 1 (branch p37 1 stop))) (by decide +kernel)).1
  have p1801 : Nat.Prime 1801 := (complete 1801 11 3 _ (branch p2 3 (branch p3 2 (branch p5 2 stop))) (by decide +kernel)).1
  have p2719 : Nat.Prime 2719 := (complete 2719 3 3 _ (branch p2 1 (branch p3 2 (branch p151 1 stop))) (by decide +kernel)).1
  have p5591 : Nat.Prime 5591 := (complete 5591 11 4 _ (branch p2 1 (branch p5 1 (branch p13 1 (branch p43 1 stop)))) (by decide +kernel)).1
  have p9239 : Nat.Prime 9239 := (complete 9239 19 4 _ (branch p2 1 (branch p31 1 (branch p149 1 stop))) (by decide +kernel)).1
  have p13597 : Nat.Prime 13597 := (complete 13597 5 4 _ (branch p2 2 (branch p3 1 (branch p11 1 (branch p103 1 stop)))) (by decide +kernel)).1
  have p102461 : Nat.Prime 102461 := (complete 102461 2 5 _ (branch p2 2 (branch p5 1 (branch p47 1 (branch p109 1 stop)))) (by decide +kernel)).1
  have p104459 : Nat.Prime 104459 := (complete 104459 2 5 _ (branch p2 1 (branch p29 1 (branch p1801 1 stop))) (by decide +kernel)).1
  have p157133 : Nat.Prime 157133 := (complete 157133 2 5 _ (branch p2 2 (branch p163 1 (branch p241 1 stop))) (by decide +kernel)).1
  have p401237 : Nat.Prime 401237 := (complete 401237 2 5 _ (branch p2 2 (branch p11 2 (branch p829 1 stop))) (by decide +kernel)).1
  have w338 : cover Decimal 338 338 :=
    fromTree 338 281 _ (branch p2 1 (branch p3 2 (branch p5 477 (branch p41 1 (branch p53 1 stop))))) (by decide +kernel)
  have w339 : cover Decimal 339 339 :=
    fromTree 339 282 _ (branch p2 1 (branch p5 478 (branch p31 1 (branch p1259 1 stop)))) (by decide +kernel)
  have w340 : cover Decimal 340 340 :=
    fromTree 340 283 _ (branch p2 1 (branch p5 478 (branch p29 1 (branch p13597 1 stop)))) (by decide +kernel)
  have w341 : cover Decimal 341 341 :=
    fromTree 341 284 _ (branch p2 1 (branch p5 480 (branch p157133 1 stop))) (by decide +kernel)
  have w342 : cover Decimal 342 342 :=
    fromTree 342 285 _ (branch p2 1 (branch p3 1 (branch p5 481 (branch p104459 1 stop)))) (by decide +kernel)
  have w343 : cover Decimal 343 343 :=
    fromTree 343 285 _ (branch p2 1 (branch p5 483 (branch p107 1 (branch p1187 1 stop)))) (by decide +kernel)
  have w344 : cover Decimal 344 344 :=
    fromTree 344 286 _ (branch p2 1 (branch p5 484 (branch p13 1 (branch p37 1 (branch p521 1 stop))))) (by decide +kernel)
  have w345 : cover Decimal 345 345 :=
    fromTree 345 287 _ (branch p2 1 (branch p3 1 (branch p5 485 (branch p29 1 (branch p73 1 (branch p79 1 stop)))))) (by decide +kernel)
  have w346 : cover Decimal 346 346 :=
    fromTree 346 288 _ (branch p2 1 (branch p5 487 (branch p29 1 (branch p6977 1 stop)))) (by decide +kernel)
  have w347 : cover Decimal 347 347 :=
    fromTree 347 289 _ (branch p2 1 (branch p5 488 (branch p401237 1 stop))) (by decide +kernel)
  have w348 : cover Decimal 348 348 :=
    fromTree 348 290 _ (branch p2 1 (branch p5 490 (branch p59 1 (branch p2719 1 stop)))) (by decide +kernel)
  have w349 : cover Decimal 349 349 :=
    fromTree 349 290 _ (branch p2 1 (branch p5 492 (branch p61 1 (branch p1049 1 stop)))) (by decide +kernel)
  have w350 : cover Decimal 350 350 :=
    fromTree 350 291 _ (branch p2 1 (branch p5 493 (branch p23 1 (branch p5591 1 stop)))) (by decide +kernel)
  have w351 : cover Decimal 351 351 :=
    fromTree 351 292 _ (branch p2 1 (branch p3 4 (branch p5 494 (branch p3181 1 stop)))) (by decide +kernel)
  have w352 : cover Decimal 352 352 :=
    fromTree 352 293 _ (branch p2 1 (branch p5 496 (branch p102461 1 stop))) (by decide +kernel)
  have w353 : cover Decimal 353 353 :=
    fromTree 353 294 _ (branch p2 1 (branch p5 497 (branch p23 1 (branch p9239 1 stop)))) (by decide +kernel)
  exact (chain (chain (chain (chain w338 w339) (chain w340 w341)) (chain (chain w342 w343) (chain w344 w345))) (chain (chain (chain w346 w347) (chain w348 w349)) (chain (chain w350 w351) (chain w352 w353))))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private theorem chunk354 : cover Decimal 354 369 := by
  have p977 : Nat.Prime 977 := (complete 977 3 3 _ (branch p2 4 (branch p61 1 stop)) (by decide +kernel)).1
  have p1459 : Nat.Prime 1459 := (complete 1459 3 3 _ (branch p2 1 (branch p3 6 stop)) (by decide +kernel)).1
  have p2557 : Nat.Prime 2557 := (complete 2557 2 3 _ (branch p2 2 (branch p3 2 (branch p71 1 stop))) (by decide +kernel)).1
  have p3089 : Nat.Prime 3089 := (complete 3089 3 3 _ (branch p2 4 (branch p193 1 stop)) (by decide +kernel)).1
  have p5521 : Nat.Prime 5521 := (complete 5521 11 4 _ (branch p2 4 (branch p3 1 (branch p5 1 (branch p23 1 stop)))) (by decide +kernel)).1
  have p7253 : Nat.Prime 7253 := (complete 7253 2 4 _ (branch p2 2 (branch p7 2 (branch p37 1 stop))) (by decide +kernel)).1
  have p12721 : Nat.Prime 12721 := (complete 12721 13 4 _ (branch p2 4 (branch p3 1 (branch p5 1 (branch p53 1 stop)))) (by decide +kernel)).1
  have p13177 : Nat.Prime 13177 := (complete 13177 5 4 _ (branch p2 3 (branch p3 3 (branch p61 1 stop))) (by decide +kernel)).1
  have p14591 : Nat.Prime 14591 := (complete 14591 11 4 _ (branch p2 1 (branch p5 1 (branch p1459 1 stop))) (by decide +kernel)).1
  have p87547 : Nat.Prime 87547 := (complete 87547 2 5 _ (branch p2 1 (branch p3 1 (branch p14591 1 stop))) (by decide +kernel)).1
  have p140689 : Nat.Prime 140689 := (complete 140689 7 5 _ (branch p2 4 (branch p3 2 (branch p977 1 stop))) (by decide +kernel)).1
  have p328249 : Nat.Prime 328249 := (complete 328249 7 5 _ (branch p2 3 (branch p3 2 (branch p47 1 (branch p97 1 stop)))) (by decide +kernel)).1
  have w354 : cover Decimal 354 354 :=
    fromTree 354 294 _ (branch p2 1 (branch p5 498 (branch p7 1 (branch p19 1 (branch p3089 1 stop))))) (by decide +kernel)
  have w355 : cover Decimal 355 355 :=
    fromTree 355 295 _ (branch p2 1 (branch p5 500 (branch p7 1 (branch p23 1 (branch p1021 1 stop))))) (by decide +kernel)
  have w356 : cover Decimal 356 356 :=
    fromTree 356 296 _ (branch p2 1 (branch p5 501 (branch p328249 1 stop))) (by decide +kernel)
  have w357 : cover Decimal 357 357 :=
    fromTree 357 297 _ (branch p2 1 (branch p5 503 (branch p137 1 (branch p977 1 stop)))) (by decide +kernel)
  have w358 : cover Decimal 358 358 :=
    fromTree 358 298 _ (branch p2 1 (branch p3 1 (branch p5 504 (branch p87547 1 stop)))) (by decide +kernel)
  have w359 : cover Decimal 359 359 :=
    fromTree 359 299 _ (branch p2 1 (branch p5 506 (branch p41 1 (branch p2557 1 stop)))) (by decide +kernel)
  have w360 : cover Decimal 360 360 :=
    fromTree 360 299 _ (branch p2 1 (branch p3 1 (branch p5 509 (branch p19 1 (branch p149 1 stop))))) (by decide +kernel)
  have w361 : cover Decimal 361 361 :=
    fromTree 361 300 _ (branch p2 1 (branch p3 1 (branch p5 508 (branch p11 1 (branch p12721 1 stop))))) (by decide +kernel)
  have w362 : cover Decimal 362 362 :=
    fromTree 362 301 _ (branch p2 1 (branch p5 510 (branch p163 1 (branch p1031 1 stop)))) (by decide +kernel)
  have w363 : cover Decimal 363 363 :=
    fromTree 363 302 _ (branch p2 1 (branch p5 511 (branch p61 1 (branch p5521 1 stop)))) (by decide +kernel)
  have w364 : cover Decimal 364 364 :=
    fromTree 364 303 _ (branch p2 1 (branch p5 513 (branch p140689 1 stop))) (by decide +kernel)
  have w365 : cover Decimal 365 365 :=
    fromTree 365 304 _ (branch p2 1 (branch p5 514 (branch p37 1 (branch p7253 1 stop)))) (by decide +kernel)
  have w366 : cover Decimal 366 366 :=
    fromTree 366 304 _ (branch p2 1 (branch p3 2 (branch p5 516 (branch p67 1 (branch p179 1 stop))))) (by decide +kernel)
  have w367 : cover Decimal 367 367 :=
    fromTree 367 305 _ (branch p2 1 (branch p5 517 (branch p29 1 (branch p41 1 (branch p181 1 stop))))) (by decide +kernel)
  have w368 : cover Decimal 368 368 :=
    fromTree 368 306 _ (branch p2 1 (branch p3 1 (branch p5 518 (branch p11 1 (branch p13177 1 stop))))) (by decide +kernel)
  have w369 : cover Decimal 369 369 :=
    fromTree 369 307 _ (branch p2 1 (branch p3 1 (branch p5 521 (branch p7 1 (branch p11 1 (branch p151 1 stop)))))) (by decide +kernel)
  exact (chain (chain (chain (chain w354 w355) (chain w356 w357)) (chain (chain w358 w359) (chain w360 w361))) (chain (chain (chain w362 w363) (chain w364 w365)) (chain (chain w366 w367) (chain w368 w369))))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private theorem chunk370 : cover Decimal 370 385 := by
  have p349 : Nat.Prime 349 := (complete 349 2 3 _ (branch p2 2 (branch p3 1 (branch p29 1 stop))) (by decide +kernel)).1
  have p2143 : Nat.Prime 2143 := (complete 2143 3 3 _ (branch p2 1 (branch p3 2 (branch p7 1 (branch p17 1 stop)))) (by decide +kernel)).1
  have p2617 : Nat.Prime 2617 := (complete 2617 5 3 _ (branch p2 3 (branch p3 1 (branch p109 1 stop))) (by decide +kernel)).1
  have p2957 : Nat.Prime 2957 := (complete 2957 2 3 _ (branch p2 2 (branch p739 1 stop)) (by decide +kernel)).1
  have p3491 : Nat.Prime 3491 := (complete 3491 2 3 _ (branch p2 1 (branch p5 1 (branch p349 1 stop))) (by decide +kernel)).1
  have p3701 : Nat.Prime 3701 := (complete 3701 2 3 _ (branch p2 2 (branch p5 2 (branch p37 1 stop))) (by decide +kernel)).1
  have p6577 : Nat.Prime 6577 := (complete 6577 5 4 _ (branch p2 4 (branch p3 1 (branch p137 1 stop))) (by decide +kernel)).1
  have p6983 : Nat.Prime 6983 := (complete 6983 5 4 _ (branch p2 1 (branch p3491 1 stop)) (by decide +kernel)).1
  have p8429 : Nat.Prime 8429 := (complete 8429 2 4 _ (branch p2 2 (branch p7 2 (branch p43 1 stop))) (by decide +kernel)).1
  have p8573 : Nat.Prime 8573 := (complete 8573 2 4 _ (branch p2 2 (branch p2143 1 stop)) (by decide +kernel)).1
  have p13421 : Nat.Prime 13421 := (complete 13421 10 4 _ (branch p2 2 (branch p5 1 (branch p11 1 (branch p61 1 stop)))) (by decide +kernel)).1
  have p17077 : Nat.Prime 17077 := (complete 17077 2 4 _ (branch p2 2 (branch p3 1 (branch p1423 1 stop))) (by decide +kernel)).1
  have p51439 : Nat.Prime 51439 := (complete 51439 3 4 _ (branch p2 1 (branch p3 1 (branch p8573 1 stop))) (by decide +kernel)).1
  have p115421 : Nat.Prime 115421 := (complete 115421 2 5 _ (branch p2 2 (branch p5 1 (branch p29 1 (branch p199 1 stop)))) (by decide +kernel)).1
  have w370 : cover Decimal 370 370 :=
    fromTree 370 308 _ (branch p2 1 (branch p3 1 (branch p5 521 (branch p31 1 (branch p3701 1 stop))))) (by decide +kernel)
  have w371 : cover Decimal 371 371 :=
    fromTree 371 309 _ (branch p2 1 (branch p3 1 (branch p5 523 (branch p7 1 (branch p6577 1 stop))))) (by decide +kernel)
  have w372 : cover Decimal 372 372 :=
    fromTree 372 309 _ (branch p2 1 (branch p3 1 (branch p5 525 (branch p7 1 (branch p2617 1 stop))))) (by decide +kernel)
  have w373 : cover Decimal 373 373 :=
    fromTree 373 310 _ (branch p2 1 (branch p3 2 (branch p5 527 (branch p43 1 (branch p59 1 stop))))) (by decide +kernel)
  have w374 : cover Decimal 374 374 :=
    fromTree 374 311 _ (branch p2 1 (branch p5 527 (branch p13 1 (branch p17077 1 stop)))) (by decide +kernel)
  have w375 : cover Decimal 375 375 :=
    fromTree 375 312 _ (branch p2 1 (branch p3 2 (branch p5 528 (branch p7 1 (branch p6983 1 stop))))) (by decide +kernel)
  have w376 : cover Decimal 376 376 :=
    fromTree 376 313 _ (branch p2 1 (branch p3 1 (branch p5 530 (branch p7 1 (branch p8429 1 stop))))) (by decide +kernel)
  have w377 : cover Decimal 377 377 :=
    fromTree 377 314 _ (branch p2 1 (branch p5 531 (branch p29 1 (branch p53 1 (branch p229 1 stop))))) (by decide +kernel)
  have w378 : cover Decimal 378 378 :=
    fromTree 378 314 _ (branch p2 1 (branch p5 533 (branch p7 1 (branch p11 1 (branch p17 1 (branch p109 1 stop)))))) (by decide +kernel)
  have w379 : cover Decimal 379 379 :=
    fromTree 379 315 _ (branch p2 1 (branch p3 3 (branch p5 536 (branch p419 1 stop)))) (by decide +kernel)
  have w380 : cover Decimal 380 380 :=
    fromTree 380 316 _ (branch p2 1 (branch p5 536 (branch p115421 1 stop))) (by decide +kernel)
  have w381 : cover Decimal 381 381 :=
    fromTree 381 317 _ (branch p2 1 (branch p5 537 (branch p17 1 (branch p13421 1 stop)))) (by decide +kernel)
  have w382 : cover Decimal 382 382 :=
    fromTree 382 318 _ (branch p2 1 (branch p3 2 (branch p5 538 (branch p17 1 (branch p2957 1 stop))))) (by decide +kernel)
  have w383 : cover Decimal 383 383 :=
    fromTree 383 319 _ (branch p2 1 (branch p5 541 (branch p7 1 (branch p47 1 (branch p113 1 stop))))) (by decide +kernel)
  have w384 : cover Decimal 384 384 :=
    fromTree 384 319 _ (branch p2 1 (branch p5 541 (branch p7 1 (branch p51439 1 stop)))) (by decide +kernel)
  have w385 : cover Decimal 385 385 :=
    fromTree 385 320 _ (branch p2 1 (branch p3 1 (branch p5 543 (branch p7 1 (branch p6977 1 stop))))) (by decide +kernel)
  exact (chain (chain (chain (chain w370 w371) (chain w372 w373)) (chain (chain w374 w375) (chain w376 w377))) (chain (chain (chain w378 w379) (chain w380 w381)) (chain (chain w382 w383) (chain w384 w385))))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private theorem chunk386 : cover Decimal 386 401 := by
  have p541 : Nat.Prime 541 := (complete 541 2 3 _ (branch p2 2 (branch p3 3 (branch p5 1 stop))) (by decide +kernel)).1
  have p701 : Nat.Prime 701 := (complete 701 2 3 _ (branch p2 2 (branch p5 2 (branch p7 1 stop))) (by decide +kernel)).1
  have p863 : Nat.Prime 863 := (complete 863 5 3 _ (branch p2 1 (branch p431 1 stop)) (by decide +kernel)).1
  have p881 : Nat.Prime 881 := (complete 881 3 3 _ (branch p2 4 (branch p5 1 (branch p11 1 stop))) (by decide +kernel)).1
  have p1451 : Nat.Prime 1451 := (complete 1451 2 3 _ (branch p2 1 (branch p5 2 (branch p29 1 stop))) (by decide +kernel)).1
  have p4159 : Nat.Prime 4159 := (complete 4159 3 4 _ (branch p2 1 (branch p3 3 (branch p7 1 (branch p11 1 stop)))) (by decide +kernel)).1
  have p8663 : Nat.Prime 8663 := (complete 8663 5 4 _ (branch p2 1 (branch p61 1 (branch p71 1 stop))) (by decide +kernel)).1
  have p9241 : Nat.Prime 9241 := (complete 9241 13 4 _ (branch p2 3 (branch p3 1 (branch p5 1 (branch p7 1 (branch p11 1 stop))))) (by decide +kernel)).1
  have p11813 : Nat.Prime 11813 := (complete 11813 2 4 _ (branch p2 2 (branch p2953 1 stop)) (by decide +kernel)).1
  have p20143 : Nat.Prime 20143 := (complete 20143 5 4 _ (branch p2 1 (branch p3 3 (branch p373 1 stop))) (by decide +kernel)).1
  have p20521 : Nat.Prime 20521 := (complete 20521 11 4 _ (branch p2 3 (branch p3 3 (branch p5 1 (branch p19 1 stop)))) (by decide +kernel)).1
  have p27539 : Nat.Prime 27539 := (complete 27539 2 4 _ (branch p2 1 (branch p7 2 (branch p281 1 stop))) (by decide +kernel)).1
  have p33703 : Nat.Prime 33703 := (complete 33703 5 4 _ (branch p2 1 (branch p3 1 (branch p41 1 (branch p137 1 stop)))) (by decide +kernel)).1
  have w386 : cover Decimal 386 386 :=
    fromTree 386 321 _ (branch p2 1 (branch p5 544 (branch p11 1 (branch p31 1 (branch p853 1 stop))))) (by decide +kernel)
  have w387 : cover Decimal 387 387 :=
    fromTree 387 322 _ (branch p2 1 (branch p3 3 (branch p5 547 (branch p863 1 stop)))) (by decide +kernel)
  have w388 : cover Decimal 388 388 :=
    fromTree 388 323 _ (branch p2 1 (branch p5 549 (branch p9241 1 stop))) (by decide +kernel)
  have w389 : cover Decimal 389 389 :=
    fromTree 389 324 _ (branch p2 1 (branch p5 548 (branch p11 1 (branch p29 1 (branch p1451 1 stop))))) (by decide +kernel)
  have w390 : cover Decimal 390 390 :=
    fromTree 390 324 _ (branch p2 1 (branch p3 2 (branch p5 550 (branch p20521 1 stop)))) (by decide +kernel)
  have w391 : cover Decimal 391 391 :=
    fromTree 391 325 _ (branch p2 1 (branch p3 2 (branch p5 553 (branch p17 1 (branch p97 1 stop))))) (by decide +kernel)
  have w392 : cover Decimal 392 392 :=
    fromTree 392 326 _ (branch p2 1 (branch p3 1 (branch p5 553 (branch p71 1 (branch p701 1 stop))))) (by decide +kernel)
  have w393 : cover Decimal 393 393 :=
    fromTree 393 327 _ (branch p2 1 (branch p5 556 (branch p11813 1 stop))) (by decide +kernel)
  have w394 : cover Decimal 394 394 :=
    fromTree 394 328 _ (branch p2 1 (branch p5 556 (branch p11 2 (branch p23 1 (branch p43 1 stop))))) (by decide +kernel)
  have w395 : cover Decimal 395 395 :=
    fromTree 395 329 _ (branch p2 1 (branch p5 557 (branch p7 1 (branch p33703 1 stop)))) (by decide +kernel)
  have w396 : cover Decimal 396 396 :=
    fromTree 396 329 _ (branch p2 1 (branch p5 558 (branch p541 1 (branch p881 1 stop)))) (by decide +kernel)
  have w397 : cover Decimal 397 397 :=
    fromTree 397 330 _ (branch p2 1 (branch p5 560 (branch p7 1 (branch p27539 1 stop)))) (by decide +kernel)
  have w398 : cover Decimal 398 398 :=
    fromTree 398 331 _ (branch p2 1 (branch p5 561 (branch p7 1 (branch p13 1 (branch p4159 1 stop))))) (by decide +kernel)
  have w399 : cover Decimal 399 399 :=
    fromTree 399 332 _ (branch p2 1 (branch p5 564 (branch p19 1 (branch p31 1 (branch p53 1 stop))))) (by decide +kernel)
  have w400 : cover Decimal 400 400 :=
    fromTree 400 333 _ (branch p2 1 (branch p3 1 (branch p5 565 (branch p20143 1 stop)))) (by decide +kernel)
  have w401 : cover Decimal 401 401 :=
    fromTree 401 334 _ (branch p2 1 (branch p3 1 (branch p5 567 (branch p8663 1 stop)))) (by decide +kernel)
  exact (chain (chain (chain (chain w386 w387) (chain w388 w389)) (chain (chain w390 w391) (chain w392 w393))) (chain (chain (chain w394 w395) (chain w396 w397)) (chain (chain w398 w399) (chain w400 w401))))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private theorem chunk402 : cover Decimal 402 417 := by
  have p859 : Nat.Prime 859 := (complete 859 2 3 _ (branch p2 1 (branch p3 1 (branch p11 1 (branch p13 1 stop)))) (by decide +kernel)).1
  have p2347 : Nat.Prime 2347 := (complete 2347 3 3 _ (branch p2 1 (branch p3 1 (branch p17 1 (branch p23 1 stop)))) (by decide +kernel)).1
  have p2371 : Nat.Prime 2371 := (complete 2371 2 3 _ (branch p2 1 (branch p3 1 (branch p5 1 (branch p79 1 stop)))) (by decide +kernel)).1
  have p3217 : Nat.Prime 3217 := (complete 3217 5 3 _ (branch p2 4 (branch p3 1 (branch p67 1 stop))) (by decide +kernel)).1
  have p3863 : Nat.Prime 3863 := (complete 3863 5 3 _ (branch p2 1 (branch p1931 1 stop)) (by decide +kernel)).1
  have p4733 : Nat.Prime 4733 := (complete 4733 5 4 _ (branch p2 2 (branch p7 1 (branch p13 2 stop))) (by decide +kernel)).1
  have p9467 : Nat.Prime 9467 := (complete 9467 2 4 _ (branch p2 1 (branch p4733 1 stop)) (by decide +kernel)).1
  have p34361 : Nat.Prime 34361 := (complete 34361 3 4 _ (branch p2 3 (branch p5 1 (branch p859 1 stop))) (by decide +kernel)).1
  have p165079 : Nat.Prime 165079 := (complete 165079 15 5 _ (branch p2 1 (branch p3 4 (branch p1019 1 stop))) (by decide +kernel)).1
  have p396373 : Nat.Prime 396373 := (complete 396373 2 5 _ (branch p2 2 (branch p3 1 (branch p17 1 (branch p29 1 (branch p67 1 stop))))) (by decide +kernel)).1
  have w402 : cover Decimal 402 402 :=
    fromTree 402 334 _ (branch p2 1 (branch p5 567 (branch p103 1 (branch p2347 1 stop)))) (by decide +kernel)
  have w403 : cover Decimal 403 403 :=
    fromTree 403 335 _ (branch p2 1 (branch p5 569 (branch p23 1 (branch p41 1 (branch p103 1 stop))))) (by decide +kernel)
  have w404 : cover Decimal 404 404 :=
    fromTree 404 336 _ (branch p2 1 (branch p5 570 (branch p17 1 (branch p101 1 (branch p113 1 stop))))) (by decide +kernel)
  have w405 : cover Decimal 405 405 :=
    fromTree 405 337 _ (branch p2 1 (branch p5 571 (branch p163 1 (branch p2371 1 stop)))) (by decide +kernel)
  have w406 : cover Decimal 406 406 :=
    fromTree 406 338 _ (branch p2 1 (branch p5 573 (branch p7 2 (branch p3217 1 stop)))) (by decide +kernel)
  have w407 : cover Decimal 407 407 :=
    fromTree 407 339 _ (branch p2 1 (branch p3 2 (branch p5 574 (branch p34361 1 stop)))) (by decide +kernel)
  have w408 : cover Decimal 408 408 :=
    fromTree 408 339 _ (branch p2 1 (branch p3 3 (branch p5 577 (branch p13 1 (branch p71 1 stop))))) (by decide +kernel)
  have w409 : cover Decimal 409 409 :=
    fromTree 409 340 _ (branch p2 1 (branch p3 1 (branch p5 580 (branch p23 1 (branch p29 1 stop))))) (by decide +kernel)
  have w410 : cover Decimal 410 410 :=
    fromTree 410 341 _ (branch p2 1 (branch p3 1 (branch p5 578 (branch p165079 1 stop)))) (by decide +kernel)
  have w411 : cover Decimal 411 411 :=
    fromTree 411 342 _ (branch p2 1 (branch p5 581 (branch p7 1 (branch p53 1 (branch p107 1 stop))))) (by decide +kernel)
  have w412 : cover Decimal 412 412 :=
    fromTree 412 343 _ (branch p2 1 (branch p5 581 (branch p396373 1 stop))) (by decide +kernel)
  have w413 : cover Decimal 413 413 :=
    fromTree 413 344 _ (branch p2 1 (branch p5 584 (branch p11 1 (branch p2971 1 stop)))) (by decide +kernel)
  have w414 : cover Decimal 414 414 :=
    fromTree 414 344 _ (branch p2 1 (branch p3 2 (branch p5 585 (branch p7 1 (branch p1019 1 stop))))) (by decide +kernel)
  have w415 : cover Decimal 415 415 :=
    fromTree 415 345 _ (branch p2 1 (branch p5 586 (branch p37 1 (branch p3449 1 stop)))) (by decide +kernel)
  have w416 : cover Decimal 416 416 :=
    fromTree 416 346 _ (branch p2 1 (branch p3 3 (branch p5 587 (branch p9467 1 stop)))) (by decide +kernel)
  have w417 : cover Decimal 417 417 :=
    fromTree 417 347 _ (branch p2 1 (branch p3 3 (branch p5 589 (branch p3863 1 stop)))) (by decide +kernel)
  exact (chain (chain (chain (chain w402 w403) (chain w404 w405)) (chain (chain w406 w407) (chain w408 w409))) (chain (chain (chain w410 w411) (chain w412 w413)) (chain (chain w414 w415) (chain w416 w417))))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private theorem chunk418 : cover Decimal 418 433 := by
  have p563 : Nat.Prime 563 := (complete 563 2 3 _ (branch p2 1 (branch p281 1 stop)) (by decide +kernel)).1
  have p1663 : Nat.Prime 1663 := (complete 1663 3 3 _ (branch p2 1 (branch p3 1 (branch p277 1 stop))) (by decide +kernel)).1
  have p1811 : Nat.Prime 1811 := (complete 1811 6 3 _ (branch p2 1 (branch p5 1 (branch p181 1 stop))) (by decide +kernel)).1
  have p2843 : Nat.Prime 2843 := (complete 2843 2 3 _ (branch p2 1 (branch p7 2 (branch p29 1 stop))) (by decide +kernel)).1
  have p3001 : Nat.Prime 3001 := (complete 3001 14 3 _ (branch p2 3 (branch p3 1 (branch p5 3 stop))) (by decide +kernel)).1
  have p3557 : Nat.Prime 3557 := (complete 3557 2 3 _ (branch p2 2 (branch p7 1 (branch p127 1 stop))) (by decide +kernel)).1
  have p4831 : Nat.Prime 4831 := (complete 4831 3 4 _ (branch p2 1 (branch p3 1 (branch p5 1 (branch p7 1 (branch p23 1 stop))))) (by decide +kernel)).1
  have p6653 : Nat.Prime 6653 := (complete 6653 2 4 _ (branch p2 2 (branch p1663 1 stop)) (by decide +kernel)).1
  have p9133 : Nat.Prime 9133 := (complete 9133 6 4 _ (branch p2 2 (branch p3 1 (branch p761 1 stop))) (by decide +kernel)).1
  have p14461 : Nat.Prime 14461 := (complete 14461 2 4 _ (branch p2 2 (branch p3 1 (branch p5 1 (branch p241 1 stop)))) (by decide +kernel)).1
  have p23369 : Nat.Prime 23369 := (complete 23369 3 4 _ (branch p2 3 (branch p23 1 (branch p127 1 stop))) (by decide +kernel)).1
  have p33893 : Nat.Prime 33893 := (complete 33893 2 4 _ (branch p2 2 (branch p37 1 (branch p229 1 stop))) (by decide +kernel)).1
  have p43633 : Nat.Prime 43633 := (complete 43633 5 4 _ (branch p2 4 (branch p3 3 (branch p101 1 stop))) (by decide +kernel)).1
  have p54799 : Nat.Prime 54799 := (complete 54799 3 4 _ (branch p2 1 (branch p3 1 (branch p9133 1 stop))) (by decide +kernel)).1
  have p59359 : Nat.Prime 59359 := (complete 59359 6 4 _ (branch p2 1 (branch p3 1 (branch p13 1 (branch p761 1 stop)))) (by decide +kernel)).1
  have p85577 : Nat.Prime 85577 := (complete 85577 3 5 _ (branch p2 3 (branch p19 1 (branch p563 1 stop))) (by decide +kernel)).1
  have p86767 : Nat.Prime 86767 := (complete 86767 3 5 _ (branch p2 1 (branch p3 1 (branch p14461 1 stop))) (by decide +kernel)).1
  have p108037 : Nat.Prime 108037 := (complete 108037 2 5 _ (branch p2 2 (branch p3 2 (branch p3001 1 stop))) (by decide +kernel)).1
  have p406717 : Nat.Prime 406717 := (complete 406717 6 5 _ (branch p2 2 (branch p3 1 (branch p33893 1 stop))) (by decide +kernel)).1
  have w418 : cover Decimal 418 418 :=
    fromTree 418 348 _ (branch p2 1 (branch p3 1 (branch p5 590 (branch p13 1 (branch p59 1 (branch p89 1 stop)))))) (by decide +kernel)
  have w419 : cover Decimal 419 419 :=
    fromTree 419 348 _ (branch p2 1 (branch p5 591 (branch p406717 1 stop))) (by decide +kernel)
  have w420 : cover Decimal 420 420 :=
    fromTree 420 349 _ (branch p2 1 (branch p3 1 (branch p5 593 (branch p54799 1 stop)))) (by decide +kernel)
  have w421 : cover Decimal 421 421 :=
    fromTree 421 350 _ (branch p2 1 (branch p5 594 (branch p7 2 (branch p6653 1 stop)))) (by decide +kernel)
  have w422 : cover Decimal 422 422 :=
    fromTree 422 351 _ (branch p2 1 (branch p5 596 (branch p37 1 (branch p3557 1 stop)))) (by decide +kernel)
  have w423 : cover Decimal 423 423 :=
    fromTree 423 352 _ (branch p2 1 (branch p3 1 (branch p5 597 (branch p86767 1 stop)))) (by decide +kernel)
  have w424 : cover Decimal 424 424 :=
    fromTree 424 353 _ (branch p2 1 (branch p3 1 (branch p5 600 (branch p11 1 (branch p17 1 (branch p37 1 stop)))))) (by decide +kernel)
  have w425 : cover Decimal 425 425 :=
    fromTree 425 353 _ (branch p2 1 (branch p3 2 (branch p5 600 (branch p23369 1 stop)))) (by decide +kernel)
  have w426 : cover Decimal 426 426 :=
    fromTree 426 354 _ (branch p2 1 (branch p5 601 (branch p7 1 (branch p59359 1 stop)))) (by decide +kernel)
  have w427 : cover Decimal 427 427 :=
    fromTree 427 355 _ (branch p2 1 (branch p5 603 (branch p59 1 (branch p2843 1 stop)))) (by decide +kernel)
  have w428 : cover Decimal 428 428 :=
    fromTree 428 356 _ (branch p2 1 (branch p5 604 (branch p11 1 (branch p17 1 (branch p1811 1 stop))))) (by decide +kernel)
  have w429 : cover Decimal 429 429 :=
    fromTree 429 357 _ (branch p2 1 (branch p3 1 (branch p5 607 (branch p13 1 (branch p691 1 stop))))) (by decide +kernel)
  have w430 : cover Decimal 430 430 :=
    fromTree 430 358 _ (branch p2 1 (branch p5 608 (branch p11 1 (branch p4831 1 stop)))) (by decide +kernel)
  have w431 : cover Decimal 431 431 :=
    fromTree 431 358 _ (branch p2 1 (branch p5 609 (branch p108037 1 stop))) (by decide +kernel)
  have w432 : cover Decimal 432 432 :=
    fromTree 432 359 _ (branch p2 1 (branch p5 611 (branch p43633 1 stop))) (by decide +kernel)
  have w433 : cover Decimal 433 433 :=
    fromTree 433 360 _ (branch p2 1 (branch p5 612 (branch p85577 1 stop))) (by decide +kernel)
  exact (chain (chain (chain (chain w418 w419) (chain w420 w421)) (chain (chain w422 w423) (chain w424 w425))) (chain (chain (chain w426 w427) (chain w428 w429)) (chain (chain w430 w431) (chain w432 w433))))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private theorem chunk434 : cover Decimal 434 449 := by
  have p947 : Nat.Prime 947 := (complete 947 2 3 _ (branch p2 1 (branch p11 1 (branch p43 1 stop))) (by decide +kernel)).1
  have p1009 : Nat.Prime 1009 := (complete 1009 11 3 _ (branch p2 4 (branch p3 2 (branch p7 1 stop))) (by decide +kernel)).1
  have p1787 : Nat.Prime 1787 := (complete 1787 2 3 _ (branch p2 1 (branch p19 1 (branch p47 1 stop))) (by decide +kernel)).1
  have p1867 : Nat.Prime 1867 := (complete 1867 2 3 _ (branch p2 1 (branch p3 1 (branch p311 1 stop))) (by decide +kernel)).1
  have p2027 : Nat.Prime 2027 := (complete 2027 2 3 _ (branch p2 1 (branch p1013 1 stop)) (by decide +kernel)).1
  have p2861 : Nat.Prime 2861 := (complete 2861 2 3 _ (branch p2 2 (branch p5 1 (branch p11 1 (branch p13 1 stop)))) (by decide +kernel)).1
  have p8363 : Nat.Prime 8363 := (complete 8363 2 4 _ (branch p2 1 (branch p37 1 (branch p113 1 stop))) (by decide +kernel)).1
  have p12979 : Nat.Prime 12979 := (complete 12979 2 4 _ (branch p2 1 (branch p3 2 (branch p7 1 (branch p103 1 stop)))) (by decide +kernel)).1
  have p19559 : Nat.Prime 19559 := (complete 19559 13 4 _ (branch p2 1 (branch p7 1 (branch p11 1 (branch p127 1 stop)))) (by decide +kernel)).1
  have p29873 : Nat.Prime 29873 := (complete 29873 3 4 _ (branch p2 4 (branch p1867 1 stop)) (by decide +kernel)).1
  have p39877 : Nat.Prime 39877 := (complete 39877 2 4 _ (branch p2 2 (branch p3 1 (branch p3323 1 stop))) (by decide +kernel)).1
  have p59747 : Nat.Prime 59747 := (complete 59747 2 4 _ (branch p2 1 (branch p29873 1 stop)) (by decide +kernel)).1
  have p115741 : Nat.Prime 115741 := (complete 115741 6 5 _ (branch p2 2 (branch p3 2 (branch p5 1 (branch p643 1 stop)))) (by decide +kernel)).1
  have p172849 : Nat.Prime 172849 := (complete 172849 11 5 _ (branch p2 4 (branch p3 1 (branch p13 1 (branch p277 1 stop)))) (by decide +kernel)).1
  have p272737 : Nat.Prime 272737 := (complete 272737 5 5 _ (branch p2 5 (branch p3 2 (branch p947 1 stop))) (by decide +kernel)).1
  have w434 : cover Decimal 434 434 :=
    fromTree 434 361 _ (branch p2 1 (branch p5 613 (branch p172849 1 stop))) (by decide +kernel)
  have w435 : cover Decimal 435 435 :=
    fromTree 435 362 _ (branch p2 1 (branch p5 614 (branch p11 2 (branch p2861 1 stop)))) (by decide +kernel)
  have w436 : cover Decimal 436 436 :=
    fromTree 436 363 _ (branch p2 1 (branch p5 616 (branch p7 1 (branch p19559 1 stop)))) (by decide +kernel)
  have w437 : cover Decimal 437 437 :=
    fromTree 437 363 _ (branch p2 1 (branch p5 617 (branch p272737 1 stop))) (by decide +kernel)
  have w438 : cover Decimal 438 438 :=
    fromTree 438 364 _ (branch p2 1 (branch p3 1 (branch p5 619 (branch p11 1 (branch p13 1 (branch p257 1 stop)))))) (by decide +kernel)
  have w439 : cover Decimal 439 439 :=
    fromTree 439 365 _ (branch p2 1 (branch p5 620 (branch p17 1 (branch p19 2 (branch p37 1 stop))))) (by decide +kernel)
  have w440 : cover Decimal 440 440 :=
    fromTree 440 366 _ (branch p2 1 (branch p5 621 (branch p13 2 (branch p29 1 (branch p89 1 stop))))) (by decide +kernel)
  have w441 : cover Decimal 441 441 :=
    fromTree 441 367 _ (branch p2 1 (branch p3 2 (branch p5 623 (branch p11 1 (branch p1787 1 stop))))) (by decide +kernel)
  have w442 : cover Decimal 442 442 :=
    fromTree 442 368 _ (branch p2 1 (branch p5 626 (branch p7 1 (branch p2027 1 stop)))) (by decide +kernel)
  have w443 : cover Decimal 443 443 :=
    fromTree 443 368 _ (branch p2 1 (branch p5 626 (branch p11 1 (branch p12979 1 stop)))) (by decide +kernel)
  have w444 : cover Decimal 444 444 :=
    fromTree 444 369 _ (branch p2 1 (branch p5 627 (branch p11 1 (branch p41 1 (branch p619 1 stop))))) (by decide +kernel)
  have w445 : cover Decimal 445 445 :=
    fromTree 445 370 _ (branch p2 1 (branch p5 629 (branch p115741 1 stop))) (by decide +kernel)
  have w446 : cover Decimal 446 446 :=
    fromTree 446 371 _ (branch p2 1 (branch p3 3 (branch p5 630 (branch p8363 1 stop)))) (by decide +kernel)
  have w447 : cover Decimal 447 447 :=
    fromTree 447 372 _ (branch p2 1 (branch p5 632 (branch p89 1 (branch p1009 1 stop)))) (by decide +kernel)
  have w448 : cover Decimal 448 448 :=
    fromTree 448 373 _ (branch p2 1 (branch p3 1 (branch p5 633 (branch p59747 1 stop)))) (by decide +kernel)
  have w449 : cover Decimal 449 449 :=
    fromTree 449 373 _ (branch p2 1 (branch p3 2 (branch p5 634 (branch p39877 1 stop)))) (by decide +kernel)
  exact (chain (chain (chain (chain w434 w435) (chain w436 w437)) (chain (chain w438 w439) (chain w440 w441))) (chain (chain (chain w442 w443) (chain w444 w445)) (chain (chain w446 w447) (chain w448 w449))))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private theorem chunk450 : cover Decimal 450 465 := by
  have p409 : Nat.Prime 409 := (complete 409 21 3 _ (branch p2 3 (branch p3 1 (branch p17 1 stop))) (by decide +kernel)).1
  have p757 : Nat.Prime 757 := (complete 757 2 3 _ (branch p2 2 (branch p3 3 (branch p7 1 stop))) (by decide +kernel)).1
  have p1061 : Nat.Prime 1061 := (complete 1061 2 3 _ (branch p2 2 (branch p5 1 (branch p53 1 stop))) (by decide +kernel)).1
  have p1097 : Nat.Prime 1097 := (complete 1097 3 3 _ (branch p2 3 (branch p137 1 stop)) (by decide +kernel)).1
  have p1153 : Nat.Prime 1153 := (complete 1153 5 3 _ (branch p2 7 (branch p3 2 stop)) (by decide +kernel)).1
  have p3307 : Nat.Prime 3307 := (complete 3307 2 3 _ (branch p2 1 (branch p3 1 (branch p19 1 (branch p29 1 stop)))) (by decide +kernel)).1
  have p3407 : Nat.Prime 3407 := (complete 3407 5 3 _ (branch p2 1 (branch p13 1 (branch p131 1 stop))) (by decide +kernel)).1
  have p5081 : Nat.Prime 5081 := (complete 5081 3 4 _ (branch p2 3 (branch p5 1 (branch p127 1 stop))) (by decide +kernel)).1
  have p6079 : Nat.Prime 6079 := (complete 6079 17 4 _ (branch p2 1 (branch p3 1 (branch p1013 1 stop))) (by decide +kernel)).1
  have p6089 : Nat.Prime 6089 := (complete 6089 3 4 _ (branch p2 3 (branch p761 1 stop)) (by decide +kernel)).1
  have p8677 : Nat.Prime 8677 := (complete 8677 2 4 _ (branch p2 2 (branch p3 2 (branch p241 1 stop))) (by decide +kernel)).1
  have p13229 : Nat.Prime 13229 := (complete 13229 2 4 _ (branch p2 2 (branch p3307 1 stop)) (by decide +kernel)).1
  have p13879 : Nat.Prime 13879 := (complete 13879 6 4 _ (branch p2 1 (branch p3 3 (branch p257 1 stop))) (by decide +kernel)).1
  have p15233 : Nat.Prime 15233 := (complete 15233 3 4 _ (branch p2 7 (branch p7 1 (branch p17 1 stop))) (by decide +kernel)).1
  have p27551 : Nat.Prime 27551 := (complete 27551 17 4 _ (branch p2 1 (branch p5 2 (branch p19 1 (branch p29 1 stop)))) (by decide +kernel)).1
  have p30467 : Nat.Prime 30467 := (complete 30467 2 4 _ (branch p2 1 (branch p15233 1 stop)) (by decide +kernel)).1
  have w450 : cover Decimal 450 450 :=
    fromTree 450 374 _ (branch p2 1 (branch p5 636 (branch p43 1 (branch p3407 1 stop)))) (by decide +kernel)
  have w451 : cover Decimal 451 451 :=
    fromTree 451 375 _ (branch p2 1 (branch p3 1 (branch p5 637 (branch p11 1 (branch p8677 1 stop))))) (by decide +kernel)
  have w452 : cover Decimal 452 452 :=
    fromTree 452 376 _ (branch p2 1 (branch p5 639 (branch p157 1 (branch p757 1 stop)))) (by decide +kernel)
  have w453 : cover Decimal 453 453 :=
    fromTree 453 377 _ (branch p2 1 (branch p3 2 (branch p5 641 (branch p5081 1 stop)))) (by decide +kernel)
  have w454 : cover Decimal 454 454 :=
    fromTree 454 378 _ (branch p2 1 (branch p3 1 (branch p5 642 (branch p30467 1 stop)))) (by decide +kernel)
  have w455 : cover Decimal 455 455 :=
    fromTree 455 378 _ (branch p2 1 (branch p5 643 (branch p173 1 (branch p1097 1 stop)))) (by decide +kernel)
  have w456 : cover Decimal 456 456 :=
    fromTree 456 379 _ (branch p2 1 (branch p3 1 (branch p5 645 (branch p23 1 (branch p1061 1 stop))))) (by decide +kernel)
  have w457 : cover Decimal 457 457 :=
    fromTree 457 380 _ (branch p2 1 (branch p3 1 (branch p5 646 (branch p181 1 (branch p271 1 stop))))) (by decide +kernel)
  have w458 : cover Decimal 458 458 :=
    fromTree 458 381 _ (branch p2 1 (branch p5 648 (branch p179 1 (branch p331 1 stop)))) (by decide +kernel)
  have w459 : cover Decimal 459 459 :=
    fromTree 459 382 _ (branch p2 1 (branch p3 2 (branch p5 649 (branch p13229 1 stop)))) (by decide +kernel)
  have w460 : cover Decimal 460 460 :=
    fromTree 460 383 _ (branch p2 1 (branch p3 1 (branch p5 651 (branch p11 1 (branch p31 1 (branch p47 1 stop)))))) (by decide +kernel)
  have w461 : cover Decimal 461 461 :=
    fromTree 461 383 _ (branch p2 1 (branch p5 651 (branch p409 1 (branch p1153 1 stop)))) (by decide +kernel)
  have w462 : cover Decimal 462 462 :=
    fromTree 462 384 _ (branch p2 1 (branch p5 653 (branch p31 1 (branch p6079 1 stop)))) (by decide +kernel)
  have w463 : cover Decimal 463 463 :=
    fromTree 463 385 _ (branch p2 1 (branch p3 3 (branch p5 654 (branch p13879 1 stop)))) (by decide +kernel)
  have w464 : cover Decimal 464 464 :=
    fromTree 464 386 _ (branch p2 1 (branch p5 658 (branch p6089 1 stop))) (by decide +kernel)
  have w465 : cover Decimal 465 465 :=
    fromTree 465 387 _ (branch p2 1 (branch p5 657 (branch p11 1 (branch p27551 1 stop)))) (by decide +kernel)
  exact (chain (chain (chain (chain w450 w451) (chain w452 w453)) (chain (chain w454 w455) (chain w456 w457))) (chain (chain (chain w458 w459) (chain w460 w461)) (chain (chain w462 w463) (chain w464 w465))))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private theorem chunk466 : cover Decimal 466 481 := by
  have p227 : Nat.Prime 227 := by norm_num
  have p263 : Nat.Prime 263 := (complete 263 5 3 _ (branch p2 1 (branch p131 1 stop)) (by decide +kernel)).1
  have p347 : Nat.Prime 347 := (complete 347 2 3 _ (branch p2 1 (branch p173 1 stop)) (by decide +kernel)).1
  have p2083 : Nat.Prime 2083 := (complete 2083 2 3 _ (branch p2 1 (branch p3 1 (branch p347 1 stop))) (by decide +kernel)).1
  have p4027 : Nat.Prime 4027 := (complete 4027 3 3 _ (branch p2 1 (branch p3 1 (branch p11 1 (branch p61 1 stop)))) (by decide +kernel)).1
  have p7669 : Nat.Prime 7669 := (complete 7669 2 4 _ (branch p2 2 (branch p3 3 (branch p71 1 stop))) (by decide +kernel)).1
  have p8101 : Nat.Prime 8101 := (complete 8101 6 4 _ (branch p2 2 (branch p3 4 (branch p5 2 stop))) (by decide +kernel)).1
  have p8627 : Nat.Prime 8627 := (complete 8627 2 4 _ (branch p2 1 (branch p19 1 (branch p227 1 stop))) (by decide +kernel)).1
  have p10781 : Nat.Prime 10781 := (complete 10781 10 4 _ (branch p2 2 (branch p5 1 (branch p7 2 (branch p11 1 stop)))) (by decide +kernel)).1
  have p18713 : Nat.Prime 18713 := (complete 18713 3 4 _ (branch p2 3 (branch p2339 1 stop)) (by decide +kernel)).1
  have p22993 : Nat.Prime 22993 := (complete 22993 5 4 _ (branch p2 4 (branch p3 1 (branch p479 1 stop))) (by decide +kernel)).1
  have p27337 : Nat.Prime 27337 := (complete 27337 5 4 _ (branch p2 3 (branch p3 1 (branch p17 1 (branch p67 1 stop)))) (by decide +kernel)).1
  have p51307 : Nat.Prime 51307 := (complete 51307 5 4 _ (branch p2 1 (branch p3 1 (branch p17 1 (branch p503 1 stop)))) (by decide +kernel)).1
  have p124981 : Nat.Prime 124981 := (complete 124981 2 5 _ (branch p2 2 (branch p3 1 (branch p5 1 (branch p2083 1 stop)))) (by decide +kernel)).1
  have p251429 : Nat.Prime 251429 := (complete 251429 2 5 _ (branch p2 2 (branch p239 1 (branch p263 1 stop))) (by decide +kernel)).1
  have w466 : cover Decimal 466 466 :=
    fromTree 466 388 _ (branch p2 1 (branch p5 659 (branch p124981 1 stop))) (by decide +kernel)
  have w467 : cover Decimal 467 467 :=
    fromTree 467 388 _ (branch p2 1 (branch p5 660 (branch p13 1 (branch p18713 1 stop)))) (by decide +kernel)
  have w468 : cover Decimal 468 468 :=
    fromTree 468 389 _ (branch p2 1 (branch p3 1 (branch p5 661 (branch p7 1 (branch p22993 1 stop))))) (by decide +kernel)
  have w469 : cover Decimal 469 469 :=
    fromTree 469 390 _ (branch p2 1 (branch p5 665 (branch p7669 1 stop))) (by decide +kernel)
  have w470 : cover Decimal 470 470 :=
    fromTree 470 391 _ (branch p2 1 (branch p5 666 (branch p17 2 (branch p53 1 stop)))) (by decide +kernel)
  have w471 : cover Decimal 471 471 :=
    fromTree 471 392 _ (branch p2 1 (branch p3 1 (branch p5 666 (branch p51307 1 stop)))) (by decide +kernel)
  have w472 : cover Decimal 472 472 :=
    fromTree 472 392 _ (branch p2 1 (branch p5 667 (branch p29 1 (branch p10781 1 stop)))) (by decide +kernel)
  have w473 : cover Decimal 473 473 :=
    fromTree 473 393 _ (branch p2 1 (branch p3 2 (branch p5 670 (branch p47 1 (branch p59 1 stop))))) (by decide +kernel)
  have w474 : cover Decimal 474 474 :=
    fromTree 474 394 _ (branch p2 1 (branch p3 2 (branch p5 670 (branch p27337 1 stop)))) (by decide +kernel)
  have w475 : cover Decimal 475 475 :=
    fromTree 475 395 _ (branch p2 1 (branch p5 671 (branch p61 1 (branch p8101 1 stop)))) (by decide +kernel)
  have w476 : cover Decimal 476 476 :=
    fromTree 476 396 _ (branch p2 1 (branch p5 673 (branch p23 1 (branch p8627 1 stop)))) (by decide +kernel)
  have w477 : cover Decimal 477 477 :=
    fromTree 477 397 _ (branch p2 1 (branch p5 675 (branch p131 1 (branch p599 1 stop)))) (by decide +kernel)
  have w478 : cover Decimal 478 478 :=
    fromTree 478 397 _ (branch p2 1 (branch p3 1 (branch p5 676 (branch p13 1 (branch p4027 1 stop))))) (by decide +kernel)
  have w479 : cover Decimal 479 479 :=
    fromTree 479 398 _ (branch p2 1 (branch p5 677 (branch p7 1 (branch p61 1 (branch p739 1 stop))))) (by decide +kernel)
  have w480 : cover Decimal 480 480 :=
    fromTree 480 399 _ (branch p2 1 (branch p5 679 (branch p31 1 (branch p47 1 (branch p89 1 stop))))) (by decide +kernel)
  have w481 : cover Decimal 481 481 :=
    fromTree 481 400 _ (branch p2 1 (branch p5 680 (branch p251429 1 stop))) (by decide +kernel)
  exact (chain (chain (chain (chain w466 w467) (chain w468 w469)) (chain (chain w470 w471) (chain w472 w473))) (chain (chain (chain w474 w475) (chain w476 w477)) (chain (chain w478 w479) (chain w480 w481))))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private theorem chunk482 : cover Decimal 482 497 := by
  have p617 : Nat.Prime 617 := (complete 617 3 3 _ (branch p2 3 (branch p7 1 (branch p11 1 stop))) (by decide +kernel)).1
  have p1229 : Nat.Prime 1229 := (complete 1229 2 3 _ (branch p2 2 (branch p307 1 stop)) (by decide +kernel)).1
  have p1297 : Nat.Prime 1297 := (complete 1297 10 3 _ (branch p2 4 (branch p3 4 stop)) (by decide +kernel)).1
  have p1973 : Nat.Prime 1973 := (complete 1973 2 3 _ (branch p2 2 (branch p17 1 (branch p29 1 stop))) (by decide +kernel)).1
  have p3947 : Nat.Prime 3947 := (complete 3947 2 3 _ (branch p2 1 (branch p1973 1 stop)) (by decide +kernel)).1
  have p4673 : Nat.Prime 4673 := (complete 4673 3 4 _ (branch p2 6 (branch p73 1 stop)) (by decide +kernel)).1
  have p4751 : Nat.Prime 4751 := (complete 4751 19 4 _ (branch p2 1 (branch p5 3 (branch p19 1 stop))) (by decide +kernel)).1
  have p5927 : Nat.Prime 5927 := (complete 5927 5 4 _ (branch p2 1 (branch p2963 1 stop)) (by decide +kernel)).1
  have p107273 : Nat.Prime 107273 := (complete 107273 3 5 _ (branch p2 3 (branch p11 1 (branch p23 1 (branch p53 1 stop)))) (by decide +kernel)).1
  have p133201 : Nat.Prime 133201 := (complete 133201 11 5 _ (branch p2 4 (branch p3 2 (branch p5 2 (branch p37 1 stop)))) (by decide +kernel)).1
  have p160829 : Nat.Prime 160829 := (complete 160829 2 5 _ (branch p2 2 (branch p31 1 (branch p1297 1 stop))) (by decide +kernel)).1
  have p321709 : Nat.Prime 321709 := (complete 321709 2 5 _ (branch p2 2 (branch p3 1 (branch p17 1 (branch p19 1 (branch p83 1 stop))))) (by decide +kernel)).1
  have w482 : cover Decimal 482 482 :=
    fromTree 482 401 _ (branch p2 1 (branch p5 683 (branch p19 1 (branch p1063 1 stop)))) (by decide +kernel)
  have w483 : cover Decimal 483 483 :=
    fromTree 483 402 _ (branch p2 1 (branch p5 683 (branch p419 1 (branch p479 1 stop)))) (by decide +kernel)
  have w484 : cover Decimal 484 484 :=
    fromTree 484 402 _ (branch p2 1 (branch p3 1 (branch p5 684 (branch p29 1 (branch p31 1 (branch p149 1 stop)))))) (by decide +kernel)
  have w485 : cover Decimal 485 485 :=
    fromTree 485 403 _ (branch p2 1 (branch p5 686 (branch p160829 1 stop))) (by decide +kernel)
  have w486 : cover Decimal 486 486 :=
    fromTree 486 404 _ (branch p2 1 (branch p5 687 (branch p321709 1 stop))) (by decide +kernel)
  have w487 : cover Decimal 487 487 :=
    fromTree 487 405 _ (branch p2 1 (branch p5 690 (branch p11 1 (branch p41 1 (branch p59 1 stop))))) (by decide +kernel)
  have w488 : cover Decimal 488 488 :=
    fromTree 488 406 _ (branch p2 1 (branch p3 1 (branch p5 690 (branch p71 1 (branch p1229 1 stop))))) (by decide +kernel)
  have w489 : cover Decimal 489 489 :=
    fromTree 489 407 _ (branch p2 1 (branch p3 1 (branch p5 693 (branch p17 1 (branch p419 1 stop))))) (by decide +kernel)
  have w490 : cover Decimal 490 490 :=
    fromTree 490 407 _ (branch p2 1 (branch p5 694 (branch p7 1 (branch p5927 1 stop)))) (by decide +kernel)
  have w491 : cover Decimal 491 491 :=
    fromTree 491 408 _ (branch p2 1 (branch p3 1 (branch p5 694 (branch p29 1 (branch p4751 1 stop))))) (by decide +kernel)
  have w492 : cover Decimal 492 492 :=
    fromTree 492 409 _ (branch p2 1 (branch p5 696 (branch p37 1 (branch p4673 1 stop)))) (by decide +kernel)
  have w493 : cover Decimal 493 493 :=
    fromTree 493 410 _ (branch p2 1 (branch p5 697 (branch p13 1 (branch p41 1 (branch p617 1 stop))))) (by decide +kernel)
  have w494 : cover Decimal 494 494 :=
    fromTree 494 411 _ (branch p2 1 (branch p5 699 (branch p133201 1 stop))) (by decide +kernel)
  have w495 : cover Decimal 495 495 :=
    fromTree 495 412 _ (branch p2 1 (branch p5 700 (branch p67 1 (branch p3947 1 stop)))) (by decide +kernel)
  have w496 : cover Decimal 496 496 :=
    fromTree 496 412 _ (branch p2 1 (branch p5 702 (branch p107273 1 stop))) (by decide +kernel)
  have w497 : cover Decimal 497 497 :=
    fromTree 497 413 _ (branch p2 1 (branch p3 2 (branch p5 704 (branch p7 2 (branch p97 1 stop))))) (by decide +kernel)
  exact (chain (chain (chain (chain w482 w483) (chain w484 w485)) (chain (chain w486 w487) (chain w488 w489))) (chain (chain (chain w490 w491) (chain w492 w493)) (chain (chain w494 w495) (chain w496 w497))))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private theorem chunk498 : cover Decimal 498 500 := by
  have p28283 : Nat.Prime 28283 := (complete 28283 2 4 _ (branch p2 1 (branch p79 1 (branch p179 1 stop))) (by decide +kernel)).1
  have p172433 : Nat.Prime 172433 := (complete 172433 3 5 _ (branch p2 4 (branch p13 1 (branch p829 1 stop))) (by decide +kernel)).1
  have w498 : cover Decimal 498 498 :=
    fromTree 498 414 _ (branch p2 1 (branch p3 1 (branch p5 705 (branch p28283 1 stop)))) (by decide +kernel)
  have w499 : cover Decimal 499 499 :=
    fromTree 499 415 _ (branch p2 1 (branch p5 706 (branch p172433 1 stop))) (by decide +kernel)
  have w500 : cover Decimal 500 500 :=
    fromTree 500 416 _ (branch p2 1 (branch p5 710 (branch p11 2 (branch p29 1 stop)))) (by decide +kernel)
  exact (chain w498 (chain w499 w500))

theorem decimal_range : cover Decimal 2 500 :=
  (chain (chain (chain (chain (chain chunk2 chunk18) (chain chunk34 chunk50)) (chain (chain chunk66 chunk82) (chain chunk98 chunk114))) (chain (chain (chain chunk130 chunk146) (chain chunk162 chunk178)) (chain (chain chunk194 chunk210) (chain chunk226 chunk242)))) (chain (chain (chain (chain chunk258 chunk274) (chain chunk290 chunk306)) (chain (chain chunk322 chunk338) (chain chunk354 chunk370))) (chain (chain (chain chunk386 chunk402) (chain chunk418 chunk434)) (chain (chain chunk450 chunk466) (chain chunk482 chunk498)))))
end DecimalCertificates
end

section
/-!
# Wilson's decimal blocks, OEIS A205989

Private research file. All conclusions that require an analytic input name it.
Source: https://oeis.org/A205989 (David W. Wilson, 2012).
Formal statement: Sudharsan Rajendiran.
Source: https://github.com/lefttosolve2/open-math-agents/pull/295345
Credit: @ddanila for the isolated-remainder argument and original reduction.
The digit bridge below is independent of the earlier H1 solution by @AgenticEdge-CA in PR 307661.
Number Rosette framework: Justin Dehorty. The fixed-width digit map follows the
orbit of 1. The predecessor expansion supplies the prime folds for a single
Lucas test that certifies both the prime and the prescribed generator.
-/
/-!
# An unconditional interval for Wilson's decimal block conjecture

In the interval k < 3N/2, a composite denominator coprime to ten has
a nonunit remainder alone in its block. This excludes even prime powers
whose period might exceed N. Here N is the number of decimal blocks.

Source: https://oeis.org/A205989
-/

namespace WilsonReduction
open OMA.S_oeis_a205989

private theorem cop_mod {a k : ℕ} : (a % k).Coprime k ↔ a.Coprime k := by
  unfold Nat.Coprime
  rw [← Nat.gcd_rec, Nat.gcd_comm k a]

private theorem last_block {N k : ℕ} (hn : 10 ≤ N) (hk : 0 < k)
    (small : 2*k < 3*N) (cover : (∀ a < N, ∃ i : ℕ, N * (10^i % k) / k = a)) : N ≤ k ∧ Nat.Coprime 10 k := by
  obtain ⟨i,hi⟩ := cover (N-1) (by omega)
  have hlo := (Nat.le_div_iff_mul_le hk).mp hi.ge
  rw [Nat.sub_mul, one_mul] at hlo
  have hr := Nat.mod_lt (10^i) hk
  have h : N * k ≤ N * (10^i % k) + k := by omega
  have hr' : 10^i % k + 1 = k := by
    by_contra ne
    have := Nat.mul_le_mul_left N (show 10^i % k + 2 ≤ k by omega)
    nlinarith
  have nk : N ≤ k := by nlinarith [congrArg (N * ·) hr']
  refine ⟨nk, ?_⟩
  have nz : i ≠ 0 := by
    intro e
    rw [e, pow_zero, Nat.mod_eq_of_lt (by omega : 1 < k)] at hr'
    omega
  apply Nat.Coprime.of_dvd_left (dvd_pow_self 10 nz)
  rw [← cop_mod, show 10^i % k = k-1 by omega, Nat.coprime_self_sub_left hk]
  exact Nat.coprime_one_left k

private theorem middle {N m : ℕ} (hm : 2 ≤ m) (co : N.Coprime m) :
    ∃ j < m, m ≤ 3*(N*j % m) ∧ 3*(N*j % m) ≤ 2*m := by
  let _ : NeZero m := ⟨by omega⟩
  let z : ZMod m := (N : ZMod m)⁻¹ * ↑(m/2)
  refine ⟨z.val, ZMod.val_lt _, ?_⟩
  have inv : (N : ZMod m)⁻¹ * N = 1 := by
    simpa only [ZMod.natCast_zmod_val] using ZMod.val_inv_mul co
  have eq : N * z.val % m = m/2 := by
    rw [← ZMod.val_natCast, Nat.cast_mul, ZMod.natCast_zmod_val]
    unfold z
    rw [← mul_assoc, mul_comm (N : ZMod m), inv, one_mul, ZMod.val_natCast,
      Nat.mod_eq_of_lt (by omega : m/2 < m)]
  rw [eq]
  omega

/-- The nonunit d*j is the sole integer in the block with index N*j/m. -/
private theorem isolate {N d m j r : ℕ} (hm : 2 ≤ m) (hd : 2 ≤ d)
    (small : 2*(d*m) < 3*N) (lo : m ≤ 3*(N*j % m)) (hi : 3*(N*j % m) ≤ 2*m)
    (eq : N*r/(d*m) = N*j/m) : r = d*j := by
  have pos : 0 < d*m := by positivity
  have l := (Nat.le_div_iff_mul_le pos).mp eq.ge
  have h := (Nat.div_lt_iff_lt_mul pos).mp (Nat.lt_succ_of_le eq.le)
  have id := congrArg (d * ·) (Nat.mod_add_div (N*j) m)
  have l' := Nat.mul_le_mul_left d lo
  have h' := Nat.mul_le_mul_left d hi
  rcases lt_trichotomy r (d*j) with hr | hr | hr
  · have := Nat.mul_le_mul_left N hr
    nlinarith only [this, small, h', id, l]
  · exact hr
  · have := Nat.mul_le_mul_left N hr
    nlinarith only [this, small, l', id, h]

theorem prime_of_cover {n k : ℕ} (hn : 1 ≤ n) (hk : 0 < k)
    (small : 2*k < 3*10^n) (cover : (∀ a < (10^n), ∃ i : ℕ, (10^n) * (10^i % k) / k = a)) : k.Prime := by
  have big : 10 ≤ 10^n := by simpa using Nat.pow_le_pow_right (by decide : 0 < 10) hn
  obtain ⟨nk,co⟩ := last_block big hk small cover
  by_contra np
  obtain ⟨d,dvd,hd,lt⟩ := (Nat.not_prime_iff_exists_dvd_lt (by omega : 2 ≤ k)).mp np
  obtain ⟨m,rfl⟩ := dvd
  have hm : 2 ≤ m := by
    by_contra! h
    nlinarith
  obtain ⟨j,hj,lo,hi⟩ := middle hm ((co.pow_left n).of_dvd_right (dvd_mul_left _ _))
  have a : 10^n*j/m < 10^n := (Nat.div_lt_iff_lt_mul (by omega)).mpr
    (Nat.mul_lt_mul_of_pos_left hj (by positivity))
  obtain ⟨i,eq⟩ := cover _ a
  have unit := cop_mod.mpr (co.pow_left i)
  rw [isolate hm hd small lo hi eq] at unit
  have dd := (unit.of_dvd_left (dvd_mul_right d j)).eq_one_of_dvd (dvd_mul_right d m)
  omega

private theorem rem_pow (p i : ℕ) : ((10 : ZMod p)^i).val = 10^i % p := by
  rw [← ZMod.val_natCast, Nat.cast_pow, Nat.cast_ofNat]

theorem candidate_of_small {n k : ℕ} (hn : 1 ≤ n) (hk : 0 < k)
    (small : 2*k < 3*10^n) (cover : (∀ a < (10^n), ∃ i : ℕ, (10^n) * (10^i % k) / k = a)) : k ∈ Cands n := by
  have big : 10 ≤ 10^n := by simpa using Nat.pow_le_pow_right (by decide : 0 < 10) hn
  obtain ⟨nk,co⟩ := last_block big hk small cover
  have pr := prime_of_cover hn hk small cover
  let _ : Fact k.Prime := ⟨pr⟩
  have ten : (10 : ZMod k) ≠ 0 := by
    intro h
    have := ZMod.val_inv_mul co
    rw [Nat.cast_ofNat, h, mul_zero] at this
    exact zero_ne_one this
  refine ⟨pr,nk,?_⟩
  let D := orderOf (10 : ZMod k)
  have dvd : D ∣ k-1 := orderOf_dvd_iff_pow_eq_one.mpr (ZMod.pow_card_sub_one_eq_one ten)
  have dp : 0 < D := Nat.pos_of_dvd_of_pos dvd (by omega)
  let f := fun i : ℕ => 10^n * (10^i % k) / k
  have sub : Finset.range (10^n) ⊆ (Finset.range D).image f := by
    intro a ha
    obtain ⟨i,rfl⟩ := cover a (Finset.mem_range.mp ha)
    refine Finset.mem_image.mpr ⟨i % D, Finset.mem_range.mpr (Nat.mod_lt i dp), ?_⟩
    unfold f D
    rw [← rem_pow, pow_mod_orderOf, rem_pow]
  have bound := (Finset.card_le_card sub).trans Finset.card_image_le
  rw [Finset.card_range, Finset.card_range] at bound
  obtain ⟨m,hm⟩ := dvd
  change D = _
  rcases m with _ | _ | m
  · simp at hm; omega
  · simpa using hm.symm
  · have := Nat.mul_le_mul_left D (show 2 ≤ m+1+1 by omega)
    omega

private theorem residue {p r : ℕ} (hp : p.Prime) (hp' : 10 < p)
    (full : orderOf (10 : ZMod p) = p-1) (hr : 0 < r) (rp : r < p) :
    ∃ i : ℕ, 10^i % p = r := by
  let _ : Fact p.Prime := ⟨hp⟩
  have ten : (10 : ZMod p) ≠ 0 := by
    have h := ZMod.val_natCast p 10
    rw [Nat.cast_ofNat, Nat.mod_eq_of_lt hp'] at h
    intro hz
    simp [hz] at h
  let f := fun i : ℕ => ((10 : ZMod p)^i).val
  have sub : (Finset.range (p-1)).image f ⊆ Finset.Ico 1 p := by
    intro a ha
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ha
    have ne : f i ≠ 0 := by
      intro he
      have hh := ZMod.natCast_zmod_val ((10 : ZMod p)^i)
      rw [show ((10 : ZMod p)^i).val = 0 from he, Nat.cast_zero] at hh
      exact pow_ne_zero i ten hh.symm
    exact Finset.mem_Ico.mpr ⟨Nat.pos_of_ne_zero ne, ZMod.val_lt _⟩
  have inj : Set.InjOn f ↑(Finset.range (p-1)) := by
    intro i hi j hj eq
    apply pow_injOn_Iio_orderOf (x := (10 : ZMod p))
    · rw [full]; exact Finset.mem_range.mp hi
    · rw [full]; exact Finset.mem_range.mp hj
    · simpa only [f, ZMod.natCast_zmod_val] using congrArg (Nat.cast : ℕ → ZMod p) eq
  have e := Finset.eq_of_subset_of_card_le sub (by rw [Finset.card_image_of_injOn inj,
    Finset.card_range, Nat.card_Ico])
  obtain ⟨i,_,hi⟩ := Finset.mem_image.mp (e.symm ▸ (Finset.mem_Ico.mpr ⟨hr,rp⟩) :
    r ∈ (Finset.range (p-1)).image f)
  exact ⟨i,(rem_pow p i).symm.trans hi⟩

theorem covers_candidate {n p : ℕ} (hn : 1 ≤ n) (hp : p ∈ Cands n) :
    (∀ a < (10^n), ∃ i : ℕ, (10^n) * (10^i % p) / p = a) := by
  obtain ⟨pr,ge,full⟩ := hp
  have big : 10 ≤ 10^n := by simpa using Nat.pow_le_pow_right (by decide : 0 < 10) hn
  have lt : 10^n < p := by
    refine lt_of_le_of_ne ge ?_
    intro e
    have dv : 2 ∣ p := e ▸ dvd_pow (by decide : 2 ∣ 10) (by omega : n ≠ 0)
    have := (Nat.dvd_prime pr).mp dv
    omega
  intro a ha
  let r := a*p / 10^n + 1
  have base : a*p < 10^n*r := by
    unfold r
    rw [mul_add,mul_one]
    have := Nat.mod_add_div (a*p) (10^n)
    have := Nat.mod_lt (a*p) (by positivity : 0 < 10^n)
    omega
  have upper : 10^n*r < (a+1)*p := by
    unfold r
    rw [mul_add,mul_one,add_mul,one_mul]
    have := Nat.mul_div_le (a*p) (10^n)
    omega
  have rp : r < p := by
    have hh := Nat.mul_le_mul_right p ha
    by_contra! h
    have := Nat.mul_le_mul_left (10^n) h
    exact (upper.trans_le hh).not_ge this
  obtain ⟨i,hi⟩ := residue (r := r) pr (by omega) full (Nat.succ_pos _) rp
  refine ⟨i, ?_⟩
  rw [hi]
  exact le_antisymm (Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul pr.pos).mpr upper))
    ((Nat.le_div_iff_mul_le pr.pos).mpr base.le)

/-- Long division, including the initial block and any nonrepeating prefix. -/
def H1 : Prop := ∀ n k : ℕ, 1 ≤ n → 0 < k → (AllBlocks n k ↔ (∀ a < (10^n), ∃ i : ℕ, (10^n) * (10^i % k) / k = a))

end WilsonReduction

/-!
The matched fold for an n-digit block. A period hypothesis or a coprimality
assumption on k would lose precisely the transient positions.
-/
namespace WilsonTransfer
open OMA.S_oeis_a205989 WilsonReduction

def decode (n : ℕ) (z : Fin (10^n)) : Fin n → Fin 10 :=
  fun t => ⟨z.val / 10^(n-(t.val+1)) % 10, Nat.mod_lt _ (by decide)⟩

private lemma digits_unique {a b n : ℕ} (ha : a < 10^n) (hb : b < 10^n)
    (same : ∀ j : ℕ, j < n → a / 10^j % 10 = b / 10^j % 10) : a = b := by
  induction n generalizing a b with
  | zero => simp only [pow_zero] at ha hb; omega
  | succ n ih =>
    have equal := same 0 (by omega)
    simp only [pow_zero, Nat.div_one] at equal
    rw [pow_succ] at ha hb
    have e : a/10 = b/10 := by
      apply ih (by omega) (by omega)
      intro j hj
      simpa only [Nat.div_div_eq_div_mul, pow_succ'] using same (j+1) (by omega)
    omega

theorem all_strings (n : ℕ) : Function.Bijective (decode n) := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨?_,by simp⟩
  intro a b eq
  apply Fin.ext
  apply digits_unique a.isLt b.isLt
  intro j hj
  let t : Fin n := ⟨n-(j+1),by omega⟩
  have eh : n-(t.val+1) = j := by dsimp [t];omega
  have g := congrArg Fin.val (congrFun eq t)
  simpa only [decode,eh] using g

def label (n k i : ℕ) : Fin (10^n) :=
  ⟨(10^(i+n)/k) % (10^n), Nat.mod_lt _ (by positivity)⟩

theorem matched (n k i : ℕ) :
    (label n k i).val = (10^n) * (10^i % k) / k := by
  change (10^(i+n)/k) % (10^n) = _
  rw [← Nat.mod_mul_right_div_self, pow_add, Nat.mul_mod_mul_right, Nat.mul_comm (10^i % k)]

theorem digit_at (n k i : ℕ) (t : Fin n) :
    digit k (i+1+t.val) = (decode n (label n k i) t).val := by
  let d := n - (t.val+1)
  have he : n = d + (t.val+1) := by dsimp [d];omega
  have hf : 10^n = 10^d * (10^t.val * 10) := by
    conv => lhs; rw [he, pow_add, pow_succ]
  change (10^(i+1+t.val)/k) % 10 = (10^(i+n)/k % 10^n) / 10^d % 10
  rw [hf, Nat.mod_mul_right_div_self, Nat.mod_mul_left_mod,
    Nat.div_div_eq_div_mul, Nat.mul_comm k, ← Nat.div_div_eq_div_mul,
    show i+n = (i+1+t.val)+d by omega, pow_add _ (i+1+t.val),
    Nat.mul_div_cancel _ (by positivity : 0 < 10^d)]

theorem all_blocks_iff : H1 := by
  intro n k _hn _hk
  constructor
  · intro hall a ha
    let u : Fin (10^n) := ⟨a,ha⟩
    obtain ⟨j,hj,h⟩ := hall (fun t => (decode n u t).val) (fun t => (decode n u t).isLt)
    refine ⟨j-1, ?_⟩
    have hs : label n k (j-1) = u := by
      apply (all_strings n).1
      ext t
      rw [← digit_at, Nat.sub_add_cancel hj]
      exact h t
    rw [← matched,hs]
  · intro all b hb
    let blk : Fin n → Fin 10 := fun t => ⟨b t,hb t⟩
    obtain ⟨u,hu⟩ := (all_strings n).2 blk
    obtain ⟨i,hi⟩ := all u.val u.isLt
    have e : label n k i = u := Fin.ext ((matched _ _ _).trans hi)
    refine ⟨i+1,by omega,fun t => ?_⟩
    rw [digit_at,e,hu]

end WilsonTransfer

namespace WilsonTransfer
open OMA.S_oeis_a205989 WilsonReduction RosetteOrder

private theorem m17 : 17 ∈ Cands 1 := by
  have h : Full 17 10 :=
    complete 17 10 2 _ (branch Nat.prime_two 4 stop) (by decide +kernel)
  exact ⟨h.1,by decide,h.2⟩

private lemma missNine {k : ℕ} (lo : 15 ≤ k) (hi : k < 17) :
    ¬ (∀ a < (10^1), ∃ i : ℕ, (10^1)*(10^i%k)/k=a) := by
  intro cover
  obtain ⟨i,h⟩ := cover 9 (by decide)
  rw [pow_one] at h
  have four := Nat.mod_lt (10^i) (show 0 < k by omega)
  cases i with
  | zero =>
    rw [pow_zero, Nat.mod_eq_of_lt (show 1 < k by omega)] at h
    have := (Nat.le_div_iff_mul_le (show 0 < k by omega)).mp h.ge
    omega
  | succ i =>
    have := (Nat.le_div_iff_mul_le (show 0 < k by omega)).mp h.ge
    rcases (show k = 15 ∨ k = 16 by omega) with rfl|rfl
    · have z : 5 ∣ 10^(i+1)%15 :=
        (Nat.dvd_mod_iff (by decide : 5 ∣ 15)).mpr (dvd_pow (by decide) (by omega))
      omega
    · have z : 2 ∣ 10^(i+1)%16 :=
        (Nat.dvd_mod_iff (by decide : 2 ∣ 16)).mpr (dvd_pow (by decide) (by omega))
      omega

theorem upper (n p : ℕ) (hn : 1 ≤ n) (hp : IsLeast (Cands n) p)
    (supply : 2 ≤ n → Decimal n) :
    ∀ k : ℕ, 3*10^n ≤ 2*k → k < p →
      ¬ (∀ a < (10^n), ∃ i : ℕ, (10^n)*(10^i % k)/k = a) := by
  intro k hk ht
  by_cases h : 2 ≤ n
  · obtain ⟨q,⟨hq,ho⟩,ha,hb⟩ := supply h
    have le := hp.2 (show q ∈ Cands n from ⟨hq,ha.le,ho⟩)
    omega
  · have : n=1 := by omega
    subst n
    have := hp.2 m17
    exact missNine (by norm_num at hk;omega) (by omega)

theorem bounded (n : ℕ) (hn : 1 ≤ n) (small : n ≤ 500)
    (p : ℕ) (hp : IsLeast (Cands n) p) :
    IsLeast {k : ℕ | 0 < k ∧ AllBlocks n k} p := by
  have pp := hp.1.1.pos
  refine ⟨⟨pp,(all_blocks_iff n p hn pp).mpr (covers_candidate hn hp.1)⟩,?_⟩
  intro k hk
  have hit := (all_blocks_iff n k hn hk.1).mp hk.2
  by_cases lt : 2*k < 3*10^n
  · exact hp.2 (candidate_of_small hn hk.1 lt hit)
  · exact le_of_not_gt fun h => upper n p hn hp
      (fun lo => DecimalCertificates.decimal_range n lo (by omega)) k (by omega) h hit

end WilsonTransfer
end

section
/-!
# Extend the usable interval to within a square root of twice the block count

Source: https://github.com/lefttosolve2/open-math-agents/pull/295345
Source: https://github.com/ddanila/lefttosolve/tree/main/problems/a205989
Credit: @ddanila for the isolated nonunit argument and the square-root refinement.
We use the left-open prime interval with a sufficient closed upper bound.
-/
namespace WilsonDouble
open OMA.S_oeis_a205989 RosetteOrder

private theorem cop_mod {a k : ℕ} : (a % k).Coprime k ↔ a.Coprime k := by
  unfold Nat.Coprime
  rw [← Nat.gcd_rec, Nat.gcd_comm k a]

private theorem last_block {N k : ℕ} (hn : 10 ≤ N) (hk : 0 < k)
    (small : k < 2*N) (cover : (∀ a < N, ∃ i : ℕ, N * (10^i % k) / k = a)) : N ≤ k ∧ Nat.Coprime 10 k := by
  obtain ⟨i,hi⟩ := cover (N-1) (by omega)
  have hlo := (Nat.le_div_iff_mul_le hk).mp hi.ge
  rw [Nat.sub_mul, one_mul] at hlo
  have hr := Nat.mod_lt (10^i) hk
  have h : N * k ≤ N * (10^i % k) + k := by omega
  have hr' : 10^i % k + 1 = k := by
    by_contra ne
    have := Nat.mul_le_mul_left N (show 10^i % k + 2 ≤ k by omega)
    nlinarith
  have nk : N ≤ k := by nlinarith [congrArg (N * ·) hr']
  refine ⟨nk, ?_⟩
  have nz : i ≠ 0 := by
    intro e
    rw [e, pow_zero, Nat.mod_eq_of_lt (by omega : 1 < k)] at hr'
    omega
  apply Nat.Coprime.of_dvd_left (dvd_pow_self 10 nz)
  rw [← cop_mod, show 10^i % k = k-1 by omega, Nat.coprime_self_sub_left hk]
  exact Nat.coprime_one_left k

private theorem middle {N m : ℕ} (hm : 2 ≤ m) (co : N.Coprime m) :
    ∃ j < m, m ≤ 2*(N*j % m)+1 ∧ 2*(N*j % m) ≤ m := by
  let _ : NeZero m := ⟨by omega⟩
  let z : ZMod m := (N : ZMod m)⁻¹ * ↑(m/2)
  refine ⟨z.val, ZMod.val_lt _, ?_⟩
  have inv : (N : ZMod m)⁻¹ * N = 1 := by
    simpa only [ZMod.natCast_zmod_val] using ZMod.val_inv_mul co
  have eq : N * z.val % m = m/2 := by
    rw [← ZMod.val_natCast, Nat.cast_mul, ZMod.natCast_zmod_val]
    unfold z
    rw [← mul_assoc, mul_comm (N : ZMod m), inv, one_mul, ZMod.val_natCast,
      Nat.mod_eq_of_lt (by omega : m/2 < m)]
  rw [eq]
  omega

/-- The nonunit d*j is the sole integer in the block with index N*j/m. -/
private theorem isolate {N d m j r : ℕ} (hm : 2 ≤ m) (hd : 2 ≤ d)
    (small : d*m + d ≤ 2*N) (lo : m ≤ 2*(N*j % m)+1) (hi : 2*(N*j % m) ≤ m)
    (eq : N*r/(d*m) = N*j/m) : r = d*j := by
  have pos : 0 < d*m := by positivity
  have l := (Nat.le_div_iff_mul_le pos).mp eq.ge
  have h := (Nat.div_lt_iff_lt_mul pos).mp (Nat.lt_succ_of_le eq.le)
  have id := congrArg (d * ·) (Nat.mod_add_div (N*j) m)
  have l' := Nat.mul_le_mul_left d lo
  have h' := Nat.mul_le_mul_left d hi
  rcases lt_trichotomy r (d*j) with hr | hr | hr
  · have := Nat.mul_le_mul_left N hr
    nlinarith only [this, small, hd, h', id, l]
  · exact hr
  · have := Nat.mul_le_mul_left N hr
    nlinarith only [this, small, l', id, h]

theorem prime_of_cover {n k : ℕ} (hn : 1 ≤ n) (hk : 0 < k)
    (small : k + k.sqrt ≤ 2*10^n) (cover : (∀ a < (10^n), ∃ i : ℕ, (10^n) * (10^i % k) / k = a)) : k.Prime := by
  have big : 10 ≤ 10^n := by simpa using Nat.pow_le_pow_right (by decide : 0 < 10) hn
  obtain ⟨nk,co⟩ := last_block big hk (by
    by_cases a : k < 2
    · omega
    have hu : 1 ≤ k.sqrt := Nat.le_sqrt.mpr (by omega)
    omega) cover
  refine Nat.prime_def_le_sqrt.mpr ⟨by omega,?_⟩
  intro d hd hle dvd
  have lt := hle.trans_lt (Nat.sqrt_lt_self (by omega : 1 < k))
  have sel : k + d ≤ 2*10^n := by omega
  obtain ⟨m,rfl⟩ := dvd
  have hm : 2 ≤ m := by
    by_contra! h
    nlinarith
  obtain ⟨j,hj,lo,hi⟩ := middle hm ((co.pow_left n).of_dvd_right (dvd_mul_left _ _))
  have a : 10^n*j/m < 10^n := (Nat.div_lt_iff_lt_mul (by omega)).mpr
    (Nat.mul_lt_mul_of_pos_left hj (by positivity))
  obtain ⟨i,eq⟩ := cover _ a
  have unit := cop_mod.mpr (co.pow_left i)
  rw [isolate hm hd sel lo hi eq] at unit
  have dd := (unit.of_dvd_left (dvd_mul_right d j)).eq_one_of_dvd (dvd_mul_right d m)
  omega

private theorem rem_pow (p i : ℕ) : ((10 : ZMod p)^i).val = 10^i % p := by
  rw [← ZMod.val_natCast, Nat.cast_pow, Nat.cast_ofNat]

theorem candidate_of_small {n k : ℕ} (hn : 1 ≤ n) (hk : 0 < k)
    (small : k + k.sqrt ≤ 2*10^n) (cover : (∀ a < (10^n), ∃ i : ℕ, (10^n) * (10^i % k) / k = a)) : k ∈ Cands n := by
  have big : 10 ≤ 10^n := by simpa using Nat.pow_le_pow_right (by decide : 0 < 10) hn
  obtain ⟨nk,co⟩ := last_block big hk (by
    by_cases a : k < 2
    · omega
    have hu : 1 ≤ k.sqrt := Nat.le_sqrt.mpr (by omega)
    omega) cover
  have pr := prime_of_cover hn hk small cover
  let _ : Fact k.Prime := ⟨pr⟩
  have ten : (10 : ZMod k) ≠ 0 := by
    intro h
    have := ZMod.val_inv_mul co
    rw [Nat.cast_ofNat, h, mul_zero] at this
    exact zero_ne_one this
  refine ⟨pr,nk,?_⟩
  let D := orderOf (10 : ZMod k)
  have dvd : D ∣ k-1 := orderOf_dvd_iff_pow_eq_one.mpr (ZMod.pow_card_sub_one_eq_one ten)
  have dp : 0 < D := Nat.pos_of_dvd_of_pos dvd (by omega)
  let f := fun i : ℕ => 10^n * (10^i % k) / k
  have sub : Finset.range (10^n) ⊆ (Finset.range D).image f := by
    intro a ha
    obtain ⟨i,rfl⟩ := cover a (Finset.mem_range.mp ha)
    refine Finset.mem_image.mpr ⟨i % D, Finset.mem_range.mpr (Nat.mod_lt i dp), ?_⟩
    unfold f D
    rw [← rem_pow, pow_mod_orderOf, rem_pow]
  have bound := (Finset.card_le_card sub).trans Finset.card_image_le
  rw [Finset.card_range, Finset.card_range] at bound
  obtain ⟨m,hm⟩ := dvd
  change D = _
  rcases m with _ | _ | m
  · simp at hm; omega
  · simpa using hm.symm
  · have := Nat.mul_le_mul_left D (show 2 ≤ m+1+1 by omega)
    omega


theorem from_witness {n p q : ℕ} (hn : 1 ≤ n) (hp : IsLeast (Cands n) p)
    (full : Full q 10) (lo : 10^n < q) (hi : q + q.sqrt ≤ 2*10^n) :
    IsLeast {k : ℕ | 0 < k ∧ AllBlocks n k} p := by
  have lp := hp.2 (show q ∈ Cands n from ⟨full.1,lo.le,full.2⟩)
  have pp := hp.1.1.pos
  refine ⟨⟨pp,(WilsonTransfer.all_blocks_iff n p hn pp).mpr
    (WilsonReduction.covers_candidate hn hp.1)⟩,?_⟩
  intro k hk
  by_contra! ht
  have hs := Nat.sqrt_le_sqrt (ht.le.trans lp)
  exact ht.not_ge (hp.2 (candidate_of_small hn hk.1 (by omega)
    ((WilsonTransfer.all_blocks_iff _ _ hn hk.1).mp hk.2)))

end WilsonDouble
end

theorem OMA.solution : OMA.R_oeis_a205989_R2.H1 := by
  intro n hn caseN p hp
  rcases caseN with small | ⟨q,full,lo,hi⟩
  · exact WilsonTransfer.bounded n hn small p hp
  · exact WilsonDouble.from_witness hn hp (q:=q)
      ⟨full.1,by simpa only [Nat.cast_ofNat] using full.2⟩ lo hi
