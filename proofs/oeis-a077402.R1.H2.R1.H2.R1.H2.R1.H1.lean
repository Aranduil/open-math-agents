import OMAReductions.R_oeis_a077402_R1_H2_R1_H2_R1_H2_R1

/-!
# Ternary reversal, with a uniform divisibility check

Modulo 8, multiplying by 3 is its own inverse. A reversed word
therefore differs from the original by a factor which depends only
on the length. Two steps always leave a multiple of 4. The extra
hypothesis in the interval statement is thus unnecessary.

We evaluate the actual reversal in fixed-width blocks.
-/

namespace TernaryBlocks
open OMA.S_oeis_a077402

private lemma mirror (ds : List ℕ) :
    3 * Nat.ofDigits 3 ds.reverse ≡ 3^ds.length * Nat.ofDigits 3 ds [MOD 8] := by
  induction ds with
  | nil => decide
  | cons d ds ih =>
    rw [Nat.ofDigits_reverse_cons, Nat.ofDigits_cons, List.length_cons, pow_succ]
    calc
      _ = 3 * Nat.ofDigits 3 ds.reverse + 3^ds.length * 3 * d := by ring
      _ ≡ 9 * (3^ds.length * Nat.ofDigits 3 ds) + 3^ds.length * 3 * d [MOD 8] := by
        have p : (1 : ℕ) ≡ 9 [MOD 8] := by decide
        have q := p.mul_left (3^ds.length * Nat.ofDigits 3 ds)
        rw [mul_one, mul_comm _ 9] at q
        exact (ih.trans q).add_right _
      _ = _ := by ring

private lemma twice {x r : ℕ} (hr : 2*r ∣ 8) (hx : r ∣ x) :
    2*r ∣ revAdd3 x := by
  have q := mirror (Nat.digits 3 x)
  rw [Nat.ofDigits_digits] at q
  have congr : 3 * revAdd3 x ≡ (3 + 3^(Nat.digits 3 x).length)*x [MOD 8] := by
    rw [revAdd3, mul_add, add_mul]
    exact q.add_left _
  have ev : 2 ∣ 3 + 3^(Nat.digits 3 x).length := by
    exact even_iff_two_dvd.mp ((show Odd (3:ℕ) by decide).add_odd
      ((show Odd (3:ℕ) by decide).pow))
  have a := (congr.dvd_iff hr).mpr (Nat.mul_dvd_mul ev hx)
  have b : Nat.Coprime (2*r) 3 :=
    Nat.Coprime.of_dvd_left hr (by decide : Nat.Coprime 8 3)
  exact b.dvd_of_dvd_mul_left a

theorem automatic (x : ℕ) :
    4 ∣ revAdd3^[2] x ∧ 8 ∣ revAdd3^[3] x := by
  have a : 2 ∣ revAdd3 x := twice (r:=1) (by decide) (one_dvd x)
  have b : 4 ∣ revAdd3^[2] x := twice (r:=2) (by decide) a
  exact ⟨b, by rw [Function.iterate_succ_apply']; exact twice (r:=4) (by decide) b⟩

private def feed (a n : ℕ) :=
  Nat.ofDigits 3 (Nat.digits 3 n).reverse + a * 3^(Nat.digits 3 n).length

private lemma one (a n : ℕ) (hn : n ≠ 0) :
    feed a n = feed (3*a+n%3) (n/3) := by
  unfold feed
  rw [Nat.digits_eq_cons_digits_div (by decide : 1 < 3) hn,
    Nat.ofDigits_reverse_cons, List.length_cons, pow_succ]
  ring

private def pad : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k+1, n => 3^k*(n%3) + pad k (n/3)

private lemma drop_high (k n : ℕ) : pad k (n%3^k) = pad k n := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
    rw [pad, pad, pow_succ', Nat.mod_mul_right_mod, Nat.mod_mul_right_div_self, ih]

private lemma group (k n a : ℕ) (hn : 3^k ≤ n) :
    feed a n = feed (a*3^k + pad k n) (n/3^k) := by
  induction k generalizing n a with
  | zero => simp [pad]
  | succ k ih =>
    rw [pow_succ] at hn
    have h : 3^k ≤ n/3 := (Nat.le_div_iff_mul_le (by decide)).mpr hn
    rw [one a n (by have := Nat.pow_pos (by decide : 0 < 3) (n:=k); omega),
      ih _ _ h, pad, Nat.div_div_eq_div_mul, ← pow_succ']
    congr 1
    ring

-- Six digits including leading zeroes, in ten bits.
private def tape : ℕ :=
  0x2d8794f2a1d942863650c50af5ca35e6c5e48686d280d6a26bcbc9455e1ae004341ab3ddc3a67e62c988b53a11eb4704ce98d701f61247c2ca65a62ce48554627dd04046c674ce09d58223e244c43eaadb83165a59c748251608e90674aa8fd4c165ee3ec08b55e23be846449e8cd40136ba71cd49a57620e1849432a7dac2e64e56c687f50a05ecc764e69ed882562a4dc44ac5be32e605b47a83d1c0a69668cb09155217df44040eb0dd0376725fc8c8852e0eea86d4c295d641c60644c20a359a29e3c524567acf8016d277ceca058e26e304f44aaddc4346665cc80855220be9c6a4b692d58195fa41c14b25d638e786149289d34106ae6ecc89756a1de0c46426a4da02b64253c5c7c4fe02ec0734da9bd7c2261e4ac38a95b22fe545846e80d100768a65ca48e54614de83d402b5de43c68664ca08d54213ebc724d69ad782161a49c34a85ae2ee505746a7fd0c066ce76ce89f58a25e2c4e446acdc0336625bc7c8451e0ae98694b291d54185f640c10b15d237e746048e88d300f6aa6dcc4965661ce0845422a3d9c2a63e52c587b4fa01ed4784eea0d90276324fc4cae5c634e685d48285d240c69e6acb89355a19dfc42416b2dd83967a61c948a53610eb06f4ca97d6c1e60e46c28a55a22be445445e7cd00036c273cdc9c57e22e204b43aa9db43065658c708151207e8c664a68ed48155ea3dc04b45de3ae806349a8bd3c126b670cd0995721fe144842ea6da82d64a55c647e50604ec8754e29dd84246264cc40ab5ba31e5c5a47682d180969267cac9054e16df03f40aafdcc3666e5ec888752a0dea46c4be94d601b60243c1ca259628e385145279cf4006d678cf0a159227e345044eaedc83566a5dc84865260cea06b4ba93d5c1a5fe42c18b35da39e7c624968ad38116b26fccc9856e1ee104742aa5da42c64654c607d50203ec4744de9cd80236224bc3caa5b630e585947281d140868e66ca88f54a15dec3e406b4de03b68263c9c8c53e12eb8714d299d742061648c30a75aa2de4c564667ed08056ca75ce49e58624e284d442abdbc3265e5ac788351a09e94684ae90d50175f23fc0cb05ce36e705f48a87d2c0e6a66ccc0955621be044441ea2d982963a51c547a4f600ed0774ea9fd8c2662e4ec48ad5c233e645c47e84d200b69a69cb49255618df841412b1dd43867660c90895320feac6e4c696d681d60a45c24a459e2ae405345a7bcfc026be72cd89b57a21e1c4a436a8db02f65257c6c8050e06e88654a28dd44145e63cc00

private def flip (i : ℕ) := (tape >>> (10*i)) % 1024

set_option maxRecDepth 5000 in
private theorem six : ∀ i : Fin 729, flip i.val = pad 6 i.val := by
  decide +kernel

private lemma jump (n a : ℕ) (h : 729 ≤ n) :
    feed a n = feed (a*729 + flip (n%729)) (n/729) := by
  have q : flip (n%729) = pad 6 (n%729) := six ⟨_,Nat.mod_lt _ (by decide)⟩
  rw [q, show pad 6 (n%729) = pad 6 n from drop_high 6 n]
  exact group 6 n a h

-- Zero is rejected, in particular when the fuel bound is insufficient.
private def run : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | j+1, n, a =>
    if n < 729 then
      if n = 0 then a else run j (n/3) (3*a+n%3)
    else run j (n/729) (a*729 + flip (n%729))

private lemma run_ok (j n a : ℕ) (h : run j n a ≠ 0) :
    run j n a = feed a n := by
  induction j generalizing n a with
  | zero => exact (h rfl).elim
  | succ j ih =>
    rw [run] at h ⊢
    split at h
    · rename_i lo
      rw [if_pos lo]
      split at h
      · rename_i z
        subst n
        simp [feed]
      · rename_i nz
        rw [if_neg nz, ih _ _ h, ← one a n nz]
    · rename_i hi
      rw [if_neg hi, ih _ _ h, ← jump n a (not_lt.mp hi)]

private def test : ℕ → ℕ → Bool
  | 0, _ => true
  | k+1, n =>
    let r := run 216 n 0
    !(r == 0) && !(n%3^24 == r%3^24) &&
      (if k = 912 then n%3^23 == r%3^23 else true) &&
      test k (n+r)

def rev (n : ℕ) := Nat.ofDigits 3 (Nat.digits 3 n).reverse

def differs (k n : ℕ) : Prop := n % 3^k ≠ rev n % 3^k

private lemma tested {k n : ℕ} (ok : test k n = true) (j : ℕ) (hj : j < k) :
    differs 24 (revAdd3^[j] n) ∧ (k = j+913 → ¬ differs 23 (revAdd3^[j] n)) := by
  induction k generalizing j n with
  | zero => omega
  | succ k ih =>
    rw [test] at ok
    simp only [Bool.and_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne] at ok
    obtain ⟨⟨⟨h0,h24⟩,h23⟩,hs⟩ := ok
    have eq : run 216 n 0 = rev n := by
      rw [run_ok _ _ _ h0, feed, zero_mul, add_zero, rev]
    rw [eq] at h24 h23 hs
    cases j with
    | zero =>
      refine ⟨h24, fun e => ?_⟩
      rw [if_pos (show k = 912 by omega), beq_iff_eq] at h23
      exact fun h => h h23
    | succ j =>
      rw [Function.iterate_succ_apply]
      change test k (revAdd3 n) = true at hs
      have t := ih hs j (by omega)
      exact ⟨t.1,fun e => t.2 (by omega)⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
private theorem checked : test 2048 103 = true := by decide +kernel

theorem gap {j : ℕ} (h : j < 2048) : differs 24 (revAdd3^[j] 103) :=
  (tested checked j h).1

theorem tight : ¬ differs 23 (revAdd3^[1135] 103) :=
  (tested checked 1135 (by decide)).2 rfl

theorem noHit {j : ℕ} (h : j < 2048) : ¬ isPalBase3 (revAdd3^[j] 103) := by
  intro s
  apply gap h
  unfold isPalBase3 at s
  rw [rev, s, Nat.ofDigits_digits]

end TernaryBlocks

theorem OMA.solution : OMA.R_oeis_a077402_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro j _ hi _
  exact TernaryBlocks.noHit (by omega)
