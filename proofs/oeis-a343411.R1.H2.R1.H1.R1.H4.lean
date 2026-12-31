import OMAReductions.R_oeis_a343411_R1_H2_R1_H1_R1
import Mathlib

/-!
Split H4 interval 100000000 < n at n = 550000000.
-/

namespace OMA.R_oeis_a343411_R1_H2_R1_H1_R1_H4_R1

def H1 : Prop :=
  ∀ n : ℕ, 100000000 < n → n ≤ 550000000 → n ≤ 1000000000 → n % 4 = 3 →
    ∃ x y z w : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x^3 + y^3/2 + z^3/3 + 2^w = n

def H2 : Prop :=
  ∀ n : ℕ, 550000000 < n → n ≤ 1000000000 → n % 4 = 3 →
    ∃ x y z w : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x^3 + y^3/2 + z^3/3 + 2^w = n

theorem main : H1 → H2 → OMA.R_oeis_a343411_R1_H2_R1_H1_R1.H4 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 550000000
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_oeis_a343411_R1_H2_R1_H1_R1_H4_R1

section

/-!
For each residue r modulo 128 with r % 4 = 3 the bit numbered b certifies the value
550000000 + r - 128b. Combine the two floor terms first, shifting the longer
row by each member of the shorter one. For speed, skip row pairs in which
both rows have fewer than 9 entries. Then add even cubes and powers of two
with exponent at least seven. The final 10122 tuples are packed in 37-bit
fields. A kernel check for each residue covers 3515626 consecutive quotients,
including the boundary on either side if the residue extends past the interval.

Source: https://oeis.org/A343411 (Zhi-Wei Sun, numerical verification by Giovanni Resta).
The checker is adapted from @para1lel's proof for residue 1 modulo 4, building on
the reversed bitsets of @Ho2ru and @teeverc and the packed tuples of @sunidhiashtekar.
Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a343411.R1.H2.R1.H1.R1.H2.lean
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/181335 (via LTS Wiki)
-- Credit: @para1lel (original verifier), @Falcury (adaptation and new tables)
-/

namespace CubeStrips

private def collect (f : ℕ → ℕ) (base : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k+1, p => if p = 0 then 0 else f (p % base) ||| collect f base k (p / base)

private theorem collect_sound {f : ℕ → ℕ} {base k p b : ℕ}
    (h : (collect f base k p).testBit b = true) : ∃ j, (f j).testBit b = true := by
  induction k generalizing p with
  | zero => simp [collect] at h
  | succ k ih =>
    rw [collect] at h
    split at h
    · simp at h
    · rw [Nat.testBit_or, Bool.or_eq_true] at h
      exact h.elim (fun hv => ⟨_, hv⟩) ih

/-- With entries in increasing order the two subtrees have short bitsets.
The bound at each leaf is checked, so the order itself need not be trusted. -/
private def tree (f : ℕ → ℕ) (width r : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, top, p =>
    let v := f (p % (1 <<< width))
    if v % 128 = r ∧ v / 128 ≤ top then 1 <<< (top - v / 128) else 0
  | d+1, top, p =>
    let len := width <<< d
    let v := f ((p >>> (len-width)) % (1 <<< width))
    let mid := min top (if p >>> len = 0 then top else v / 128)
    let left := tree f width r d mid (p % (1 <<< len))
    let right := p >>> len
    (left <<< (top-mid)) ||| (if right = 0 then 0 else tree f width r d top right)

private theorem tree_sound {f : ℕ → ℕ} {width r d top p b : ℕ}
    (h : (tree f width r d top p).testBit b = true) :
    ∃ i, f i + 128*b = 128*top + r := by
  induction d generalizing top p b with
  | zero =>
    rw [tree] at h
    split at h
    · rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] at h
      have := Nat.testBit_one_eq_true_iff_self_eq_zero.mp h.2
      exact ⟨p % (1 <<< width), by omega⟩
    · simp at h
  | succ d ih =>
    rw [tree] at h
    rw [Nat.testBit_or, Bool.or_eq_true] at h
    rcases h with hl | hr
    · rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] at hl
      obtain ⟨i, hi⟩ := ih hl.2
      exact ⟨i, by omega⟩
    · split at hr
      · simp at hr
      · exact ih hr

private def Y (i : ℕ) : ℕ := (i+1)^3 / 2
private def Z (i : ℕ) : ℕ := (i+1)^3 / 3
private def X (i : ℕ) : ℕ := (i+1)^3

private structure Row (f : ℕ → ℕ) where
  rem : ℕ
  bits : ℕ
  sound : ∀ b, bits.testBit b = true → ∃ j, f j + 128*b = 550000000 + rem

private def mkRow (f : ℕ → ℕ) (r p : ℕ) : Row f where
  rem := r
  bits := tree f 11 r 8 4296875 p
  sound := by
    intro b h
    exact tree_sound h

private def moved (word s r v : ℕ) : ℕ :=
  if (v+s) % 128 = r then word >>> ((v+s) / 128) else 0

private theorem moved_sound {word s r v b : ℕ} (h : (moved word s r v).testBit b = true) :
    ∃ c, word.testBit c = true ∧ ∀ a, a + 128*c = 550000000 + s →
      a + v + 128*b = 550000000 + r := by
  unfold moved at h
  split at h
  · rw [Nat.testBit_shiftRight] at h
    exact ⟨_, h, by omega⟩
  · simp at h

private def joinRows {f : ℕ → ℕ} (g : ℕ → ℕ) (r : ℕ) (a : Row f) (p : ℕ) : ℕ :=
  collect (fun j => moved a.bits a.rem r (g j)) 2048 160 p

private theorem joinRows_sound {f g : ℕ → ℕ} {a : Row f} {r p b : ℕ}
    (h : (joinRows g r a p).testBit b = true) :
    ∃ i j, f i + g j + 128*b = 550000000 + r := by
  obtain ⟨j, hj⟩ := collect_sound h
  obtain ⟨c, hc, add⟩ := moved_sound hj
  obtain ⟨i, hi⟩ := a.sound c hc
  exact ⟨i, j, add _ hi⟩


private def powers : ℕ := 0x5ab49ca307b9ac5a928398a418820
private def pairRep (a : ℕ) : Prop := ∃ y z, Y y + Z z = a
private def sumRep (a : ℕ) : Prop := ∃ x y z, X x + Y y + Z z = a

private structure Strip (P : ℕ → Prop) (r : ℕ) where
  bits : ℕ
  sound : ∀ b, bits.testBit b = true → ∃ a, P a ∧ a + 128*b = 550000000 + r

private def fromY (r : ℕ) (row : Row Y) (p : ℕ) : Strip pairRep r where
  bits := joinRows Z r row p
  sound := by
    intro b h
    obtain ⟨y,z,hv⟩ := joinRows_sound h
    exact ⟨_, ⟨y,z,rfl⟩, hv⟩

private def fromZ (r : ℕ) (row : Row Z) (p : ℕ) : Strip pairRep r where
  bits := joinRows Y r row p
  sound := by
    intro b h
    obtain ⟨z,y,hv⟩ := joinRows_sound h
    rw [Nat.add_comm (Z z)] at hv
    exact ⟨_, ⟨y,z,rfl⟩, hv⟩

private def gather {P : ℕ → Prop} {r : ℕ} : List (Strip P r) → ℕ
  | [] => 0
  | a::as => a.bits ||| gather as

private theorem gather_sound {P : ℕ → Prop} {r b : ℕ} {l : List (Strip P r)}
    (h : (gather l).testBit b = true) : ∃ v, P v ∧ v + 128*b = 550000000 + r := by
  induction l with
  | nil => simp [gather] at h
  | cons a l ih =>
    rw [gather, Nat.testBit_or, Bool.or_eq_true] at h
    exact h.elim (a.sound _) ih

private def shiftX (r : ℕ) {s : ℕ} (pairs : List (Strip pairRep s)) (p : ℕ) : Strip sumRep r where
  bits := collect (fun i => moved (gather pairs) s r (X i)) 2048 125 p
  sound := by
    intro b h
    obtain ⟨i,hi⟩ := collect_sound h
    obtain ⟨c,hc,add⟩ := moved_sound hi
    obtain ⟨a,⟨y,z,ha⟩,hv⟩ := gather_sound hc
    have hsum := add a hv
    refine ⟨X i + Y y + Z z, ⟨i,y,z,rfl⟩, ?_⟩
    omega

private def regular {r : ℕ} (rows : List (Strip sumRep r)) : ℕ :=
  collect (fun w => gather rows >>> (2^w)) 32 23 powers

private def represented (n : ℕ) : Prop :=
  ∃ x y z w : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x^3 + y^3/2 + z^3/3 + 2^w = n

private theorem regular_sound {r b n : ℕ} {rows : List (Strip sumRep r)}
    (he : n + 128*b = 550000000 + r) (h : (regular rows).testBit b = true) : represented n := by
  obtain ⟨w, hw⟩ := collect_sound h
  rw [Nat.testBit_shiftRight] at hw
  obtain ⟨a,⟨x,y,z,ha⟩,hsum⟩ := gather_sound hw
  refine ⟨x+1,y+1,z+1,w+7, Nat.succ_pos _, Nat.succ_pos _, Nat.succ_pos _, ?_⟩
  change X x + Y y + Z z + 2^(w+7) = n
  rw [pow_add, show (2:ℕ)^7 = 128 by decide]
  omega

private def extra (v : ℕ) : ℕ :=
  X (v%1024) + Y (v/1024%2048) + Z (v/2097152%2048) + 2^(v/4294967296)

private def checked {r : ℕ} (rows : List (Strip sumRep r)) (p : ℕ) : Prop :=
  let patches := tree extra 37 r 10 4296875 p
  let mask := 2^3515626 - 1
  (regular rows ||| patches) &&& mask = mask

private def goal (r : ℕ) : Prop := ∀ n : ℕ, 100000000 < n → n ≤ 550000000 →
    n % 4 = 3 → n % 128 = r → represented n

private theorem of_checked {r : ℕ} (rows : List (Strip sumRep r)) (p : ℕ)
    (h : checked rows p) : goal r := by
  intro n lo hi hpos hr
  let b := 4296875 - n/128
  have he : n + 128*b = 550000000 + r := by dsimp [b]; omega
  have hb : b < 3515626 := by unfold b; omega
  have hm : ((2^3515626-1 : ℕ).testBit b) = true := by
    rw [Nat.testBit_two_pow_sub_one, decide_eq_true_eq]; exact hb
  unfold checked at h
  have hbit := congrArg (fun w : ℕ => w.testBit b) h
  rw [Nat.testBit_and, hm, Bool.and_true, Nat.testBit_or, Bool.or_eq_true] at hbit
  rcases hbit with hit | hit
  · exact regular_sound he hit
  · obtain ⟨j, hval⟩ := tree_sound hit
    change extra j + 128*b = 550000000 + r at hval
    exact ⟨j%1024+1, j/1024%2048+1, j/2097152%2048+1, j/4294967296,
      Nat.succ_pos _, Nat.succ_pos _, Nat.succ_pos _, Nat.add_right_cancel (hval.trans he.symm)⟩

private def rowY0 := mkRow Y 0 0x203c007fefddf7be77bef5de7bc777eeddd7ba773ee5dc7b876fedddb7b676bed5da7b4767ecdd97b2763ec5d87b07600bfd7baef5ceb7d6bacf58eafd5baaf54ea7d4ba8f50e9fd3ba6f4ce97d2ba4f48e8fd1ba2f44e87d0ba0f40e800ff9f73de79cef9d739e71cdf9b735e69ccf99731e61cbf9772de59caf95729e51c9f93725e49c8f91721e41c800ff1ee3bc738df1ae33c638bf16e2bc5389f12e23c4387f0ee1bc3385f0ae13c2383f06e0bc1381f02e03c03800
private def z3 := 0x1cc3524307484c052
private def rowZ2 := mkRow Z 2 0x903085e0b966c2c0550a4142c784c092118225830801
private def y1 := 0x6f49e8bd07a
private def rowZ0 := mkRow Z 0 0x4979011fe33c4f86f07e03bef7aeefdd3b8f6eed7da3b2f62ec017fae759eadd4fa874de95d1fa2741e7dcef9c735e65cc017f2ce53c9b91f20e3bc6b8bf14e23c3b85f08e0bc0b800
private def y3 := 0x72ca58cb096
private def rowY4 := mkRow Y 4 0x401782e05a0b18602b0540a41430804e0981282460808c11021040c001
private def z127 := 0x23f4045fca10bf104
private def rowZ125 := mkRow Z 125 0x23ec1d7d0f99deb5d5faa753426647a774be91d1d03985e85d
private def y6 := 0x768ad0da0b4
private def rowZ120 := mkRow Z 120 0x11261c3e9712ca564ab84d2824d49492703a444829
private def y11 := 0x68c918a3046
private def rowY12 := mkRow Y 12 0x7eaf21dab7566abd5642b54ea8d4fa9c836a5d49a8f51902d43a835
private def z119 := 0x23e4365f8ad8be136
private def rowZ114 := mkRow Z 114 0x90d115f2b8564ac1962a6540a694c31451ca21412806
private def y17 := 0x7b4b68ed0da
private def rowY20 := mkRow Y 20 0x7f2ee5bcb78672be55ca794f08e4fc9b92f25e09c8f91721e43c039
private def z111 := 0x1f73744dc7d077074
private def rowZ109 := mkRow Z 109 0x238c11762d61ab3515e2a45189d83ac744b89111621602b051
private def y22 := 0x6288508a014
private def rowZ106 := mkRow Z 106 0x9271ee31c4b87d0ce0dc037d6f4dddba3716dcdadb43656c4d7dae3596af959a9b5069ad29a3b44682cf99db3866acc997b2c652c9f13323640c758d317628c458730b610c15813
private def y25 := 0x6148288500a
private def rowZ104 := mkRow Z 104 0x11b606bad750d3576a8d45a8a0e696d21a2b45404d
private def y27 := 0x74ca98d30a6
private def rowY28 := mkRow Y 28 0x7daeb5b6b2d650bb556a6d45a8a0f69ad2da4b4940ed15a1b416828
private def z103 := 0x1f63a64d8898760a6
private def rowY32 := mkRow Y 32 0x4037e6f8de9bc3780ecdd1b93706dcdb1b53686ccd91b13606bcd71ad3586b0159aa3526a0d39a634a690d19a2342680cf99e33a670ce01b334664cc19732c654ca193324644c818f31c634c618c016628c498830e618c2984306608c09803
private def z99 := 0x1fc3b24f08c87c0b2
private def rowZ98 := mkRow Z 98 0x9330e5fb3d96f2c655ca764b27e4cc9391ec3643c819
private def y33 := 0x6748e89d03a
private def rowY36 := mkRow Y 36 0x7e2f61d8b71662bc56c2b14e28c4f89d83625c4988f11b02c438831
private def z95 := 0x23235e5c8778b205e
private def rowZ93 := mkRow Z 93 0x12562444686af55bab15590b195aa553ea654a414626a3543a815
private def y38 := 0x6e89d0ba074
private def rowZ88 := mkRow Z 88 0x93118600ba1682c6170a81442704cc16120228420818
private def y43 := 0x40660c81883006
private def rowY44 := mkRow Y 44 0x7cae95c436564ab9552a884ca894f29a5310594928e514a22032825
private def z87 := 0x1259ae3163b86582e016
private def rowZ85 := mkRow Z 85 0x123e3bc5f88f0be0bc007feff9f3bcf76ee7dc3b6f6aecfd93b0f5eeb7d63aaf52ea013fa7e4ce93d1ba1f40e7bceb9bf34e63cbb95f28e4bc8b9001fe3f8738cf16e27c4386f0ae0fc1380f
private def y46 := 0x748a90d20a4
private def rowZ82 := mkRow Z 82 0x1175feb9d6cccf56ea7d43a798de95d1fa2743303d
private def y49 := 0x734a68cd09a
private def rowY52 := mkRow Y 52 0x7d2ea5b4b38652ba554a694708a4f49a92d24e0948e91521a41c029
private def z79 := 0x2273d459c950a70d4
private def rowZ77 := mkRow Z 77 0x122614bc9770ed9b4b095529251c2363d2624948c91702d834809
private def y54 := 0x7a8b50ea0d4
private def rowZ72 := mkRow Z 72 0x90b096043c56cac1552a8848a794c292521031432805
private def y59 := 0x6cc998b3066
private def rowY60 := mkRow Y 60 0x7d0f75ceb5d63aba16ea9d4ba874f41dd33a5748e8e81ba2742e81d
private def z71 := 0x226406598a18a6106
private def rowZ66 := mkRow Z 66 0x115a28bf1722cc56b2d14e2844d89562a23c448831
private def y65 := 0x7f4be8fd0fa
private def rowZ64 := mkRow Z 64 0x9171ce2dc4385704dfdbe3796f01d9b9b706dada9b3b646c2d79adb586aad49a7b4c692d2023343680cf59d337668cc59732b650c959131f638c658c016626c4186b0a60ec1180b
private def y67 := 0x62c8588b016
private def rowY68 := mkRow Y 68 0x7c2e85cc361642b8550a984c2884f09a1330584908e114226030821
private def z63 := 0x1df34447c7105f044
private def rowZ61 := mkRow Z 61 0x226bed71acb59432659a9b5069ad350698a68ed11a0b414026
private def y70 := 0x6688d09a034
private def rowZ56 := mkRow Z 56 0x11e60cbb96f0d657ca994727e0ec9792322e43c059
private def y75 := 0x78cb18e30c6
private def rowY76 := mkRow Y 76 0x7aae55aab4862ab554aa55490854ea9952aa5208a8d512a15424015
private def z55 := 0x1de3764787d85e076
private def rowZ50 := mkRow Z 50 0x11d60abc676ad557aa9548c8d4ea97522a3185a855
private def y81 := 0x6b4968ad05a
private def rowY84 := mkRow Y 84 0x7f0f65ccb59632be16ca994b2864fc1d93325648c8f81b22642c819
private def z47 := 0x21a32e5686b89a02e
private def rowZ45 := mkRow Z 45 0x220c1882cf85c0b21582a614b261402684a091822c38440821
private def y86 := 0x728a50ca094
private def rowZ42 := mkRow Z 42 0x90f1be2bc3f84f03dfbbdf78eebdcbb7f6fcd9da7b3763ec1d77ad757ea9d47a774be91d17a173fe7f8f39cf36e67cc396f2ae4fc9390f1ee37c638af12e1fc3f06709e0dc0f807
private def y89 := 0x714a28c508a
private def rowZ40 := mkRow Z 40 0x11a21ebdd6fac75742bd4ba7f4ce96827a3743e81d
private def y91 := 0x64c89893026
private def rowY92 := mkRow Y 92 0x79aea1c6b4d61ab355428d49a834e69a831a534868cd1502342680d
private def z39 := 0x23332c5cc6b0b302c
private def rowY96 := mkRow Y 96 0x7f6fadedbcb776eadcdb8b6f6dadadb4b680ced95b1b616bed75adb596aed55a9b5169ed35a5b4969011da2b43682cfd9eb3b672cdd9ab33662cbd96b2b652ca013b25646c858fb1d636c658bb15626c4587b0d616c258400760ac0d80b
private def z35 := 0x2393385e46e0b9038
private def rowZ34 := mkRow Z 34 0x11a604ba9692cd974a89452724db1692122a424836
private def y97 := 0x774ae8dd0ba
private def rowY100 := mkRow Y 100 0x7a2e45ac351622b4548a584a2844e89912b0544888d112216028811
private def z31 := 0x20f3a453c8908f0a4
private def rowZ29 := mkRow Z 29 0x232c0574ae21c33455caa1512a0840c714b290514a22043045
private def y102 := 0x7e8bd0fa0f4
private def rowZ24 := mkRow Z 24 0x9230c5ec3d16e2c4558a584a27c4c89311b034438811
private def y107 := 0x70ca18c3086
private def rowY108 := mkRow Y 108 0x40578ae15a2b0860ab1542a45410814e298528a420828c510a11404005
private def z23 := 0x20e3d65389588e0d6
private def rowZ21 := mkRow Z 21 0x93720e35c5387708e05bf37b6f0dd5b936f6d8da5b4067cccd8db035d6b4d5daa35169cd2da4345684cfd9e3396700df1b333660cb595327648c858f31b630c558930f618c2584007c0cc0d803
private def y110 := 0x64889092024
private def rowZ18 := mkRow Z 18 0x91b0b6133cd6dac3556aa649a7b4c692d24c3343680d
private def y113 := 0x6348688d01a
private def rowY116 := mkRow Y 116 0x792ee1c4b49612b255c289492824e49b8312524848c917022424809
private def z15 := 0x1251c731441c65047014
private def rowZ13 := mkRow Z 13 0x23c4768b2fe5ccb395f0bd96ca794326e4bc1762b23e44c839
private def y118 := 0x6a8950aa054
private def rowZ8 := mkRow Z 8 0x1155fab95690cd56aa7542a720da9551ea25424035
private def y123 := 0x7ccb98f30e6
private def rowY124 := mkRow Y 124 0x7faef5beb6867abf55ea7d4d08f4fe9bd2fa5a09e8fd17a1f43403d
private def z7 := 0x1c634641871846046
private def pairs3 := ([
    fromY 3 rowY0 z3,
    fromZ 3 rowZ2 y1,
    fromZ 3 rowZ0 y3,
    fromY 3 rowY4 z127,
    fromZ 3 rowZ125 y6,
    fromZ 3 rowZ120 y11,
    fromY 3 rowY12 z119,
    fromZ 3 rowZ114 y17,
    fromY 3 rowY20 z111,
    fromZ 3 rowZ109 y22,
    fromZ 3 rowZ106 y25,
    fromZ 3 rowZ104 y27,
    fromY 3 rowY28 z103,
    fromY 3 rowY32 z99,
    fromZ 3 rowZ98 y33,
    fromY 3 rowY36 z95,
    fromZ 3 rowZ93 y38,
    fromZ 3 rowZ88 y43,
    fromY 3 rowY44 z87,
    fromZ 3 rowZ85 y46,
    fromZ 3 rowZ82 y49,
    fromY 3 rowY52 z79,
    fromZ 3 rowZ77 y54,
    fromZ 3 rowZ72 y59,
    fromY 3 rowY60 z71,
    fromZ 3 rowZ66 y65,
    fromZ 3 rowZ64 y67,
    fromY 3 rowY68 z63,
    fromZ 3 rowZ61 y70,
    fromZ 3 rowZ56 y75,
    fromY 3 rowY76 z55,
    fromZ 3 rowZ50 y81,
    fromY 3 rowY84 z47,
    fromZ 3 rowZ45 y86,
    fromZ 3 rowZ42 y89,
    fromZ 3 rowZ40 y91,
    fromY 3 rowY92 z39,
    fromY 3 rowY96 z35,
    fromZ 3 rowZ34 y97,
    fromY 3 rowY100 z31,
    fromZ 3 rowZ29 y102,
    fromZ 3 rowZ24 y107,
    fromY 3 rowY108 z23,
    fromZ 3 rowZ21 y110,
    fromZ 3 rowZ18 y113,
    fromY 3 rowY116 z15,
    fromZ 3 rowZ13 y118,
    fromZ 3 rowZ8 y123,
    fromY 3 rowY124 z7] : List (Strip pairRep 3))
private def y5 := 0x7a4b48e90d2
private def y7 := 0x75cab8d70ae
private def y10 := 0x718a30c608c
private def z123 := 0x1e535049474065050
private def y15 := 0x6bc978af05e
private def z115 := 0x122221308584620a1008
private def y21 := 0x6648c899032
private def y26 := 0x7d8bb0f60ec
private def z107 := 0x22033a5806e8a003a
private def y29 := 0x6c4988b1062
private def y31 := 0x77caf8df0be
private def y37 := 0x724a48c9092
private def y42 := 0x698930a604c
private def z91 := 0x2153b05548c0950b0
private def y47 := 0x63c8788f01e
private def y50 := 0x6f89f0be07c
private def z83 := 0x1b43223d068834022
private def y53 := 0x7e4bc8f90f2
private def y58 := 0x758ab0d60ac
private def z75 := 0x1cd3204346804d020
private def y63 := 0x6fc9f8bf07e
private def z67 := 0x22c4125b0a48ac112
private def y69 := 0x6a4948a9052
private def y71 := 0x65c8b89702e
private def y74 := 0x6188308600c
private def z59 := 0x122a0830a5206288800a
private def y79 := 0x7bcb78ef0de
private def z51 := 0x1e438249080864082
private def y85 := 0x764ac8d90b2
private def y90 := 0x6d89b0b606c
private def z43 := 0x1fd3804f48007d080
private def y93 := 0x7c4b88f10e2
private def y95 := 0x67c8f89f03e
private def y101 := 0x62484889012
private def y106 := 0x798b30e60cc
private def z27 := 0x23836a5e07a8b806a
private def y111 := 0x73ca78cf09e
private def y114 := 0x7f8bf0fe0fc
private def z19 := 0x2143e2550988940e2
private def y117 := 0x6e49c8b9072
private def y122 := 0x6588b09602c
private def z11 := 0x22d3e05b4980ad0e0
private def y127 := 0x7fcbf8ff0fe
private def pairs7 := ([
    fromY 7 rowY0 z7,
    fromY 7 rowY4 z3,
    fromZ 7 rowZ2 y5,
    fromZ 7 rowZ0 y7,
    fromZ 7 rowZ125 y10,
    fromY 7 rowY12 z123,
    fromZ 7 rowZ120 y15,
    fromY 7 rowY20 z115,
    fromZ 7 rowZ114 y21,
    fromZ 7 rowZ109 y26,
    fromY 7 rowY28 z107,
    fromZ 7 rowZ106 y29,
    fromZ 7 rowZ104 y31,
    fromY 7 rowY32 z103,
    fromY 7 rowY36 z99,
    fromZ 7 rowZ98 y37,
    fromZ 7 rowZ93 y42,
    fromY 7 rowY44 z91,
    fromZ 7 rowZ88 y47,
    fromZ 7 rowZ85 y50,
    fromY 7 rowY52 z83,
    fromZ 7 rowZ82 y53,
    fromZ 7 rowZ77 y58,
    fromY 7 rowY60 z75,
    fromZ 7 rowZ72 y63,
    fromY 7 rowY68 z67,
    fromZ 7 rowZ66 y69,
    fromZ 7 rowZ64 y71,
    fromZ 7 rowZ61 y74,
    fromY 7 rowY76 z59,
    fromZ 7 rowZ56 y79,
    fromY 7 rowY84 z51,
    fromZ 7 rowZ50 y85,
    fromZ 7 rowZ45 y90,
    fromY 7 rowY92 z43,
    fromZ 7 rowZ42 y93,
    fromZ 7 rowZ40 y95,
    fromY 7 rowY96 z39,
    fromY 7 rowY100 z35,
    fromZ 7 rowZ34 y101,
    fromZ 7 rowZ29 y106,
    fromY 7 rowY108 z27,
    fromZ 7 rowZ24 y111,
    fromZ 7 rowZ21 y114,
    fromY 7 rowY116 z19,
    fromZ 7 rowZ18 y117,
    fromZ 7 rowZ13 y122,
    fromY 7 rowY124 z11,
    fromZ 7 rowZ8 y127] : List (Strip pairRep 7))
private def y9 := 0x754aa8d50aa
private def y14 := 0x7c8b90f20e4
private def y19 := 0x7ecbd8fb0f6
private def y30 := 0x688910a2044
private def y35 := 0x6ac958ab056
private def y41 := 0x6d49a8b506a
private def y51 := 0x76cad8db0b6
private def y57 := 0x794b28e50ca
private def y62 := 0x40460881082004
private def y73 := 0x6548a89502a
private def y78 := 0x6c8990b2064
private def y83 := 0x6ec9d8bb076
private def y94 := 0x788b10e20c4
private def y99 := 0x7acb58eb0d6
private def y105 := 0x7d4ba8f50ea
private def y115 := 0x66c8d89b036
private def y121 := 0x694928a504a
private def y126 := 0x708a10c2084
private def pairs11 := ([
    fromY 11 rowY0 z11,
    fromZ 11 rowZ8 y3,
    fromY 11 rowY4 z7,
    fromZ 11 rowZ2 y9,
    fromZ 11 rowZ0 y11,
    fromY 11 rowY12 z127,
    fromZ 11 rowZ125 y14,
    fromZ 11 rowZ120 y19,
    fromY 11 rowY20 z119,
    fromZ 11 rowZ114 y25,
    fromY 11 rowY28 z111,
    fromZ 11 rowZ109 y30,
    fromY 11 rowY32 z107,
    fromZ 11 rowZ106 y33,
    fromZ 11 rowZ104 y35,
    fromY 11 rowY36 z103,
    fromZ 11 rowZ98 y41,
    fromY 11 rowY44 z95,
    fromZ 11 rowZ93 y46,
    fromZ 11 rowZ88 y51,
    fromY 11 rowY52 z87,
    fromZ 11 rowZ85 y54,
    fromZ 11 rowZ82 y57,
    fromY 11 rowY60 z79,
    fromZ 11 rowZ77 y62,
    fromZ 11 rowZ72 y67,
    fromY 11 rowY68 z71,
    fromZ 11 rowZ66 y73,
    fromZ 11 rowZ64 y75,
    fromY 11 rowY76 z63,
    fromZ 11 rowZ61 y78,
    fromZ 11 rowZ56 y83,
    fromY 11 rowY84 z55,
    fromZ 11 rowZ50 y89,
    fromY 11 rowY92 z47,
    fromZ 11 rowZ45 y94,
    fromY 11 rowY96 z43,
    fromZ 11 rowZ42 y97,
    fromZ 11 rowZ40 y99,
    fromY 11 rowY100 z39,
    fromZ 11 rowZ34 y105,
    fromY 11 rowY108 z31,
    fromZ 11 rowZ29 y110,
    fromZ 11 rowZ24 y115,
    fromY 11 rowY116 z23,
    fromZ 11 rowZ21 y118,
    fromZ 11 rowZ18 y121,
    fromY 11 rowY124 z15,
    fromZ 11 rowZ13 y126] : List (Strip pairRep 11))
private def y2 := 0x6b8970ae05c
private def y13 := 0x40260480881002
private def y18 := 0x778af0de0bc
private def y23 := 0x61c8388700e
private def y34 := 0x6388708e01c
private def y39 := 0x6dc9b8b706e
private def y45 := 0x784b08e10c2
private def y55 := 0x79cb38e70ce
private def y61 := 0x64488891022
private def y66 := 0x7b8b70ee0dc
private def y77 := 0x704a08c1082
private def y82 := 0x6788f09e03c
private def y87 := 0x71ca38c708e
private def y98 := 0x738a70ce09c
private def y103 := 0x7dcbb8f70ee
private def y109 := 0x684908a1042
private def y119 := 0x69c938a704e
private def y125 := 0x744a88d10a2
private def pairs15 := ([
    fromY 15 rowY0 z15,
    fromZ 15 rowZ13 y2,
    fromY 15 rowY4 z11,
    fromZ 15 rowZ8 y7,
    fromY 15 rowY12 z3,
    fromZ 15 rowZ2 y13,
    fromZ 15 rowZ0 y15,
    fromZ 15 rowZ125 y18,
    fromY 15 rowY20 z123,
    fromZ 15 rowZ120 y23,
    fromY 15 rowY28 z115,
    fromZ 15 rowZ114 y29,
    fromY 15 rowY32 z111,
    fromZ 15 rowZ109 y34,
    fromY 15 rowY36 z107,
    fromZ 15 rowZ106 y37,
    fromZ 15 rowZ104 y39,
    fromY 15 rowY44 z99,
    fromZ 15 rowZ98 y45,
    fromZ 15 rowZ93 y50,
    fromY 15 rowY52 z91,
    fromZ 15 rowZ88 y55,
    fromZ 15 rowZ85 y58,
    fromY 15 rowY60 z83,
    fromZ 15 rowZ82 y61,
    fromZ 15 rowZ77 y66,
    fromY 15 rowY68 z75,
    fromZ 15 rowZ72 y71,
    fromY 15 rowY76 z67,
    fromZ 15 rowZ66 y77,
    fromZ 15 rowZ64 y79,
    fromZ 15 rowZ61 y82,
    fromY 15 rowY84 z59,
    fromZ 15 rowZ56 y87,
    fromY 15 rowY92 z51,
    fromZ 15 rowZ50 y93,
    fromY 15 rowY96 z47,
    fromZ 15 rowZ45 y98,
    fromY 15 rowY100 z43,
    fromZ 15 rowZ42 y101,
    fromZ 15 rowZ40 y103,
    fromY 15 rowY108 z35,
    fromZ 15 rowZ34 y109,
    fromZ 15 rowZ29 y114,
    fromY 15 rowY116 z27,
    fromZ 15 rowZ24 y119,
    fromZ 15 rowZ21 y122,
    fromY 15 rowY124 z19,
    fromZ 15 rowZ18 y125] : List (Strip pairRep 15))
private def pairs19 := ([
    fromY 19 rowY0 z19,
    fromZ 19 rowZ18 y1,
    fromY 19 rowY4 z15,
    fromZ 19 rowZ13 y6,
    fromZ 19 rowZ8 y11,
    fromY 19 rowY12 z7,
    fromZ 19 rowZ2 y17,
    fromZ 19 rowZ0 y19,
    fromY 19 rowY20 z127,
    fromZ 19 rowZ125 y22,
    fromZ 19 rowZ120 y27,
    fromY 19 rowY28 z119,
    fromY 19 rowY32 z115,
    fromZ 19 rowZ114 y33,
    fromY 19 rowY36 z111,
    fromZ 19 rowZ109 y38,
    fromZ 19 rowZ106 y41,
    fromZ 19 rowZ104 y43,
    fromY 19 rowY44 z103,
    fromZ 19 rowZ98 y49,
    fromY 19 rowY52 z95,
    fromZ 19 rowZ93 y54,
    fromZ 19 rowZ88 y59,
    fromY 19 rowY60 z87,
    fromZ 19 rowZ85 y62,
    fromZ 19 rowZ82 y65,
    fromY 19 rowY68 z79,
    fromZ 19 rowZ77 y70,
    fromZ 19 rowZ72 y75,
    fromY 19 rowY76 z71,
    fromZ 19 rowZ66 y81,
    fromZ 19 rowZ64 y83,
    fromY 19 rowY84 z63,
    fromZ 19 rowZ61 y86,
    fromZ 19 rowZ56 y91,
    fromY 19 rowY92 z55,
    fromY 19 rowY96 z51,
    fromZ 19 rowZ50 y97,
    fromY 19 rowY100 z47,
    fromZ 19 rowZ45 y102,
    fromZ 19 rowZ42 y105,
    fromZ 19 rowZ40 y107,
    fromY 19 rowY108 z39,
    fromZ 19 rowZ34 y113,
    fromY 19 rowY116 z31,
    fromZ 19 rowZ29 y118,
    fromZ 19 rowZ24 y123,
    fromY 19 rowY124 z23,
    fromZ 19 rowZ21 y126] : List (Strip pairRep 19))
private def pairs23 := ([
    fromY 23 rowY0 z23,
    fromZ 23 rowZ21 y2,
    fromY 23 rowY4 z19,
    fromZ 23 rowZ18 y5,
    fromZ 23 rowZ13 y10,
    fromY 23 rowY12 z11,
    fromZ 23 rowZ8 y15,
    fromY 23 rowY20 z3,
    fromZ 23 rowZ2 y21,
    fromZ 23 rowZ0 y23,
    fromZ 23 rowZ125 y26,
    fromY 23 rowY28 z123,
    fromZ 23 rowZ120 y31,
    fromY 23 rowY32 z119,
    fromY 23 rowY36 z115,
    fromZ 23 rowZ114 y37,
    fromZ 23 rowZ109 y42,
    fromY 23 rowY44 z107,
    fromZ 23 rowZ106 y45,
    fromZ 23 rowZ104 y47,
    fromY 23 rowY52 z99,
    fromZ 23 rowZ98 y53,
    fromZ 23 rowZ93 y58,
    fromY 23 rowY60 z91,
    fromZ 23 rowZ88 y63,
    fromZ 23 rowZ85 y66,
    fromY 23 rowY68 z83,
    fromZ 23 rowZ82 y69,
    fromZ 23 rowZ77 y74,
    fromY 23 rowY76 z75,
    fromZ 23 rowZ72 y79,
    fromY 23 rowY84 z67,
    fromZ 23 rowZ66 y85,
    fromZ 23 rowZ64 y87,
    fromZ 23 rowZ61 y90,
    fromY 23 rowY92 z59,
    fromZ 23 rowZ56 y95,
    fromY 23 rowY96 z55,
    fromY 23 rowY100 z51,
    fromZ 23 rowZ50 y101,
    fromZ 23 rowZ45 y106,
    fromY 23 rowY108 z43,
    fromZ 23 rowZ42 y109,
    fromZ 23 rowZ40 y111,
    fromY 23 rowY116 z35,
    fromZ 23 rowZ34 y117,
    fromZ 23 rowZ29 y122,
    fromY 23 rowY124 z27,
    fromZ 23 rowZ24 y127] : List (Strip pairRep 23))
private def pairs27 := ([
    fromY 27 rowY0 z27,
    fromZ 27 rowZ24 y3,
    fromY 27 rowY4 z23,
    fromZ 27 rowZ21 y6,
    fromZ 27 rowZ18 y9,
    fromY 27 rowY12 z15,
    fromZ 27 rowZ13 y14,
    fromZ 27 rowZ8 y19,
    fromY 27 rowY20 z7,
    fromZ 27 rowZ2 y25,
    fromZ 27 rowZ0 y27,
    fromY 27 rowY28 z127,
    fromZ 27 rowZ125 y30,
    fromY 27 rowY32 z123,
    fromZ 27 rowZ120 y35,
    fromY 27 rowY36 z119,
    fromZ 27 rowZ114 y41,
    fromY 27 rowY44 z111,
    fromZ 27 rowZ109 y46,
    fromZ 27 rowZ106 y49,
    fromZ 27 rowZ104 y51,
    fromY 27 rowY52 z103,
    fromZ 27 rowZ98 y57,
    fromY 27 rowY60 z95,
    fromZ 27 rowZ93 y62,
    fromZ 27 rowZ88 y67,
    fromY 27 rowY68 z87,
    fromZ 27 rowZ85 y70,
    fromZ 27 rowZ82 y73,
    fromY 27 rowY76 z79,
    fromZ 27 rowZ77 y78,
    fromZ 27 rowZ72 y83,
    fromY 27 rowY84 z71,
    fromZ 27 rowZ66 y89,
    fromZ 27 rowZ64 y91,
    fromY 27 rowY92 z63,
    fromZ 27 rowZ61 y94,
    fromY 27 rowY96 z59,
    fromZ 27 rowZ56 y99,
    fromY 27 rowY100 z55,
    fromZ 27 rowZ50 y105,
    fromY 27 rowY108 z47,
    fromZ 27 rowZ45 y110,
    fromZ 27 rowZ42 y113,
    fromZ 27 rowZ40 y115,
    fromY 27 rowY116 z39,
    fromZ 27 rowZ34 y121,
    fromY 27 rowY124 z31,
    fromZ 27 rowZ29 y126] : List (Strip pairRep 27))
private def pairs31 := ([
    fromY 31 rowY0 z31,
    fromZ 31 rowZ29 y2,
    fromY 31 rowY4 z27,
    fromZ 31 rowZ24 y7,
    fromZ 31 rowZ21 y10,
    fromY 31 rowY12 z19,
    fromZ 31 rowZ18 y13,
    fromZ 31 rowZ13 y18,
    fromY 31 rowY20 z11,
    fromZ 31 rowZ8 y23,
    fromY 31 rowY28 z3,
    fromZ 31 rowZ2 y29,
    fromZ 31 rowZ0 y31,
    fromY 31 rowY32 z127,
    fromZ 31 rowZ125 y34,
    fromY 31 rowY36 z123,
    fromZ 31 rowZ120 y39,
    fromY 31 rowY44 z115,
    fromZ 31 rowZ114 y45,
    fromZ 31 rowZ109 y50,
    fromY 31 rowY52 z107,
    fromZ 31 rowZ106 y53,
    fromZ 31 rowZ104 y55,
    fromY 31 rowY60 z99,
    fromZ 31 rowZ98 y61,
    fromZ 31 rowZ93 y66,
    fromY 31 rowY68 z91,
    fromZ 31 rowZ88 y71,
    fromZ 31 rowZ85 y74,
    fromY 31 rowY76 z83,
    fromZ 31 rowZ82 y77,
    fromZ 31 rowZ77 y82,
    fromY 31 rowY84 z75,
    fromZ 31 rowZ72 y87,
    fromY 31 rowY92 z67,
    fromZ 31 rowZ66 y93,
    fromZ 31 rowZ64 y95,
    fromY 31 rowY96 z63,
    fromZ 31 rowZ61 y98,
    fromY 31 rowY100 z59,
    fromZ 31 rowZ56 y103,
    fromY 31 rowY108 z51,
    fromZ 31 rowZ50 y109,
    fromZ 31 rowZ45 y114,
    fromY 31 rowY116 z43,
    fromZ 31 rowZ42 y117,
    fromZ 31 rowZ40 y119,
    fromY 31 rowY124 z35,
    fromZ 31 rowZ34 y125] : List (Strip pairRep 31))
private def pairs35 := ([
    fromY 35 rowY0 z35,
    fromZ 35 rowZ34 y1,
    fromY 35 rowY4 z31,
    fromZ 35 rowZ29 y6,
    fromZ 35 rowZ24 y11,
    fromY 35 rowY12 z23,
    fromZ 35 rowZ21 y14,
    fromZ 35 rowZ18 y17,
    fromY 35 rowY20 z15,
    fromZ 35 rowZ13 y22,
    fromZ 35 rowZ8 y27,
    fromY 35 rowY28 z7,
    fromY 35 rowY32 z3,
    fromZ 35 rowZ2 y33,
    fromZ 35 rowZ0 y35,
    fromY 35 rowY36 z127,
    fromZ 35 rowZ125 y38,
    fromZ 35 rowZ120 y43,
    fromY 35 rowY44 z119,
    fromZ 35 rowZ114 y49,
    fromY 35 rowY52 z111,
    fromZ 35 rowZ109 y54,
    fromZ 35 rowZ106 y57,
    fromZ 35 rowZ104 y59,
    fromY 35 rowY60 z103,
    fromZ 35 rowZ98 y65,
    fromY 35 rowY68 z95,
    fromZ 35 rowZ93 y70,
    fromZ 35 rowZ88 y75,
    fromY 35 rowY76 z87,
    fromZ 35 rowZ85 y78,
    fromZ 35 rowZ82 y81,
    fromY 35 rowY84 z79,
    fromZ 35 rowZ77 y86,
    fromZ 35 rowZ72 y91,
    fromY 35 rowY92 z71,
    fromY 35 rowY96 z67,
    fromZ 35 rowZ66 y97,
    fromZ 35 rowZ64 y99,
    fromY 35 rowY100 z63,
    fromZ 35 rowZ61 y102,
    fromZ 35 rowZ56 y107,
    fromY 35 rowY108 z55,
    fromZ 35 rowZ50 y113,
    fromY 35 rowY116 z47,
    fromZ 35 rowZ45 y118,
    fromZ 35 rowZ42 y121,
    fromZ 35 rowZ40 y123,
    fromY 35 rowY124 z39] : List (Strip pairRep 35))
private def pairs39 := ([
    fromY 39 rowY0 z39,
    fromY 39 rowY4 z35,
    fromZ 39 rowZ34 y5,
    fromZ 39 rowZ29 y10,
    fromY 39 rowY12 z27,
    fromZ 39 rowZ24 y15,
    fromZ 39 rowZ21 y18,
    fromY 39 rowY20 z19,
    fromZ 39 rowZ18 y21,
    fromZ 39 rowZ13 y26,
    fromY 39 rowY28 z11,
    fromZ 39 rowZ8 y31,
    fromY 39 rowY32 z7,
    fromY 39 rowY36 z3,
    fromZ 39 rowZ2 y37,
    fromZ 39 rowZ0 y39,
    fromZ 39 rowZ125 y42,
    fromY 39 rowY44 z123,
    fromZ 39 rowZ120 y47,
    fromY 39 rowY52 z115,
    fromZ 39 rowZ114 y53,
    fromZ 39 rowZ109 y58,
    fromY 39 rowY60 z107,
    fromZ 39 rowZ106 y61,
    fromZ 39 rowZ104 y63,
    fromY 39 rowY68 z99,
    fromZ 39 rowZ98 y69,
    fromZ 39 rowZ93 y74,
    fromY 39 rowY76 z91,
    fromZ 39 rowZ88 y79,
    fromZ 39 rowZ85 y82,
    fromY 39 rowY84 z83,
    fromZ 39 rowZ82 y85,
    fromZ 39 rowZ77 y90,
    fromY 39 rowY92 z75,
    fromZ 39 rowZ72 y95,
    fromY 39 rowY96 z71,
    fromY 39 rowY100 z67,
    fromZ 39 rowZ66 y101,
    fromZ 39 rowZ64 y103,
    fromZ 39 rowZ61 y106,
    fromY 39 rowY108 z59,
    fromZ 39 rowZ56 y111,
    fromY 39 rowY116 z51,
    fromZ 39 rowZ50 y117,
    fromZ 39 rowZ45 y122,
    fromY 39 rowY124 z43,
    fromZ 39 rowZ42 y125,
    fromZ 39 rowZ40 y127] : List (Strip pairRep 39))
private def pairs43 := ([
    fromY 43 rowY0 z43,
    fromZ 43 rowZ42 y1,
    fromZ 43 rowZ40 y3,
    fromY 43 rowY4 z39,
    fromZ 43 rowZ34 y9,
    fromY 43 rowY12 z31,
    fromZ 43 rowZ29 y14,
    fromZ 43 rowZ24 y19,
    fromY 43 rowY20 z23,
    fromZ 43 rowZ21 y22,
    fromZ 43 rowZ18 y25,
    fromY 43 rowY28 z15,
    fromZ 43 rowZ13 y30,
    fromY 43 rowY32 z11,
    fromZ 43 rowZ8 y35,
    fromY 43 rowY36 z7,
    fromZ 43 rowZ2 y41,
    fromZ 43 rowZ0 y43,
    fromY 43 rowY44 z127,
    fromZ 43 rowZ125 y46,
    fromZ 43 rowZ120 y51,
    fromY 43 rowY52 z119,
    fromZ 43 rowZ114 y57,
    fromY 43 rowY60 z111,
    fromZ 43 rowZ109 y62,
    fromZ 43 rowZ106 y65,
    fromZ 43 rowZ104 y67,
    fromY 43 rowY68 z103,
    fromZ 43 rowZ98 y73,
    fromY 43 rowY76 z95,
    fromZ 43 rowZ93 y78,
    fromZ 43 rowZ88 y83,
    fromY 43 rowY84 z87,
    fromZ 43 rowZ85 y86,
    fromZ 43 rowZ82 y89,
    fromY 43 rowY92 z79,
    fromZ 43 rowZ77 y94,
    fromY 43 rowY96 z75,
    fromZ 43 rowZ72 y99,
    fromY 43 rowY100 z71,
    fromZ 43 rowZ66 y105,
    fromZ 43 rowZ64 y107,
    fromY 43 rowY108 z63,
    fromZ 43 rowZ61 y110,
    fromZ 43 rowZ56 y115,
    fromY 43 rowY116 z55,
    fromZ 43 rowZ50 y121,
    fromY 43 rowY124 z47,
    fromZ 43 rowZ45 y126] : List (Strip pairRep 43))
private def pairs47 := ([
    fromY 47 rowY0 z47,
    fromZ 47 rowZ45 y2,
    fromY 47 rowY4 z43,
    fromZ 47 rowZ42 y5,
    fromZ 47 rowZ40 y7,
    fromY 47 rowY12 z35,
    fromZ 47 rowZ34 y13,
    fromZ 47 rowZ29 y18,
    fromY 47 rowY20 z27,
    fromZ 47 rowZ24 y23,
    fromZ 47 rowZ21 y26,
    fromY 47 rowY28 z19,
    fromZ 47 rowZ18 y29,
    fromY 47 rowY32 z15,
    fromZ 47 rowZ13 y34,
    fromY 47 rowY36 z11,
    fromZ 47 rowZ8 y39,
    fromY 47 rowY44 z3,
    fromZ 47 rowZ2 y45,
    fromZ 47 rowZ0 y47,
    fromZ 47 rowZ125 y50,
    fromY 47 rowY52 z123,
    fromZ 47 rowZ120 y55,
    fromY 47 rowY60 z115,
    fromZ 47 rowZ114 y61,
    fromZ 47 rowZ109 y66,
    fromY 47 rowY68 z107,
    fromZ 47 rowZ106 y69,
    fromZ 47 rowZ104 y71,
    fromY 47 rowY76 z99,
    fromZ 47 rowZ98 y77,
    fromZ 47 rowZ93 y82,
    fromY 47 rowY84 z91,
    fromZ 47 rowZ88 y87,
    fromZ 47 rowZ85 y90,
    fromY 47 rowY92 z83,
    fromZ 47 rowZ82 y93,
    fromY 47 rowY96 z79,
    fromZ 47 rowZ77 y98,
    fromY 47 rowY100 z75,
    fromZ 47 rowZ72 y103,
    fromY 47 rowY108 z67,
    fromZ 47 rowZ66 y109,
    fromZ 47 rowZ64 y111,
    fromZ 47 rowZ61 y114,
    fromY 47 rowY116 z59,
    fromZ 47 rowZ56 y119,
    fromY 47 rowY124 z51,
    fromZ 47 rowZ50 y125] : List (Strip pairRep 47))
private def pairs51 := ([
    fromY 51 rowY0 z51,
    fromZ 51 rowZ50 y1,
    fromY 51 rowY4 z47,
    fromZ 51 rowZ45 y6,
    fromZ 51 rowZ42 y9,
    fromZ 51 rowZ40 y11,
    fromY 51 rowY12 z39,
    fromZ 51 rowZ34 y17,
    fromY 51 rowY20 z31,
    fromZ 51 rowZ29 y22,
    fromZ 51 rowZ24 y27,
    fromY 51 rowY28 z23,
    fromZ 51 rowZ21 y30,
    fromY 51 rowY32 z19,
    fromZ 51 rowZ18 y33,
    fromY 51 rowY36 z15,
    fromZ 51 rowZ13 y38,
    fromZ 51 rowZ8 y43,
    fromY 51 rowY44 z7,
    fromZ 51 rowZ2 y49,
    fromZ 51 rowZ0 y51,
    fromY 51 rowY52 z127,
    fromZ 51 rowZ125 y54,
    fromZ 51 rowZ120 y59,
    fromY 51 rowY60 z119,
    fromZ 51 rowZ114 y65,
    fromY 51 rowY68 z111,
    fromZ 51 rowZ109 y70,
    fromZ 51 rowZ106 y73,
    fromZ 51 rowZ104 y75,
    fromY 51 rowY76 z103,
    fromZ 51 rowZ98 y81,
    fromY 51 rowY84 z95,
    fromZ 51 rowZ93 y86,
    fromZ 51 rowZ88 y91,
    fromY 51 rowY92 z87,
    fromZ 51 rowZ85 y94,
    fromY 51 rowY96 z83,
    fromZ 51 rowZ82 y97,
    fromY 51 rowY100 z79,
    fromZ 51 rowZ77 y102,
    fromZ 51 rowZ72 y107,
    fromY 51 rowY108 z71,
    fromZ 51 rowZ66 y113,
    fromZ 51 rowZ64 y115,
    fromY 51 rowY116 z63,
    fromZ 51 rowZ61 y118,
    fromZ 51 rowZ56 y123,
    fromY 51 rowY124 z55] : List (Strip pairRep 51))
private def pairs55 := ([
    fromY 55 rowY0 z55,
    fromY 55 rowY4 z51,
    fromZ 55 rowZ50 y5,
    fromZ 55 rowZ45 y10,
    fromY 55 rowY12 z43,
    fromZ 55 rowZ42 y13,
    fromZ 55 rowZ40 y15,
    fromY 55 rowY20 z35,
    fromZ 55 rowZ34 y21,
    fromZ 55 rowZ29 y26,
    fromY 55 rowY28 z27,
    fromZ 55 rowZ24 y31,
    fromY 55 rowY32 z23,
    fromZ 55 rowZ21 y34,
    fromY 55 rowY36 z19,
    fromZ 55 rowZ18 y37,
    fromZ 55 rowZ13 y42,
    fromY 55 rowY44 z11,
    fromZ 55 rowZ8 y47,
    fromY 55 rowY52 z3,
    fromZ 55 rowZ2 y53,
    fromZ 55 rowZ0 y55,
    fromZ 55 rowZ125 y58,
    fromY 55 rowY60 z123,
    fromZ 55 rowZ120 y63,
    fromY 55 rowY68 z115,
    fromZ 55 rowZ114 y69,
    fromZ 55 rowZ109 y74,
    fromY 55 rowY76 z107,
    fromZ 55 rowZ106 y77,
    fromZ 55 rowZ104 y79,
    fromY 55 rowY84 z99,
    fromZ 55 rowZ98 y85,
    fromZ 55 rowZ93 y90,
    fromY 55 rowY92 z91,
    fromZ 55 rowZ88 y95,
    fromY 55 rowY96 z87,
    fromZ 55 rowZ85 y98,
    fromY 55 rowY100 z83,
    fromZ 55 rowZ82 y101,
    fromZ 55 rowZ77 y106,
    fromY 55 rowY108 z75,
    fromZ 55 rowZ72 y111,
    fromY 55 rowY116 z67,
    fromZ 55 rowZ66 y117,
    fromZ 55 rowZ64 y119,
    fromZ 55 rowZ61 y122,
    fromY 55 rowY124 z59,
    fromZ 55 rowZ56 y127] : List (Strip pairRep 55))
private def pairs59 := ([
    fromY 59 rowY0 z59,
    fromZ 59 rowZ56 y3,
    fromY 59 rowY4 z55,
    fromZ 59 rowZ50 y9,
    fromY 59 rowY12 z47,
    fromZ 59 rowZ45 y14,
    fromZ 59 rowZ42 y17,
    fromZ 59 rowZ40 y19,
    fromY 59 rowY20 z39,
    fromZ 59 rowZ34 y25,
    fromY 59 rowY28 z31,
    fromZ 59 rowZ29 y30,
    fromY 59 rowY32 z27,
    fromZ 59 rowZ24 y35,
    fromY 59 rowY36 z23,
    fromZ 59 rowZ21 y38,
    fromZ 59 rowZ18 y41,
    fromY 59 rowY44 z15,
    fromZ 59 rowZ13 y46,
    fromZ 59 rowZ8 y51,
    fromY 59 rowY52 z7,
    fromZ 59 rowZ2 y57,
    fromZ 59 rowZ0 y59,
    fromY 59 rowY60 z127,
    fromZ 59 rowZ125 y62,
    fromZ 59 rowZ120 y67,
    fromY 59 rowY68 z119,
    fromZ 59 rowZ114 y73,
    fromY 59 rowY76 z111,
    fromZ 59 rowZ109 y78,
    fromZ 59 rowZ106 y81,
    fromZ 59 rowZ104 y83,
    fromY 59 rowY84 z103,
    fromZ 59 rowZ98 y89,
    fromY 59 rowY92 z95,
    fromZ 59 rowZ93 y94,
    fromY 59 rowY96 z91,
    fromZ 59 rowZ88 y99,
    fromY 59 rowY100 z87,
    fromZ 59 rowZ85 y102,
    fromZ 59 rowZ82 y105,
    fromY 59 rowY108 z79,
    fromZ 59 rowZ77 y110,
    fromZ 59 rowZ72 y115,
    fromY 59 rowY116 z71,
    fromZ 59 rowZ66 y121,
    fromZ 59 rowZ64 y123,
    fromY 59 rowY124 z63,
    fromZ 59 rowZ61 y126] : List (Strip pairRep 59))
private def pairs63 := ([
    fromY 63 rowY0 z63,
    fromZ 63 rowZ61 y2,
    fromY 63 rowY4 z59,
    fromZ 63 rowZ56 y7,
    fromY 63 rowY12 z51,
    fromZ 63 rowZ50 y13,
    fromZ 63 rowZ45 y18,
    fromY 63 rowY20 z43,
    fromZ 63 rowZ42 y21,
    fromZ 63 rowZ40 y23,
    fromY 63 rowY28 z35,
    fromZ 63 rowZ34 y29,
    fromY 63 rowY32 z31,
    fromZ 63 rowZ29 y34,
    fromY 63 rowY36 z27,
    fromZ 63 rowZ24 y39,
    fromZ 63 rowZ21 y42,
    fromY 63 rowY44 z19,
    fromZ 63 rowZ18 y45,
    fromZ 63 rowZ13 y50,
    fromY 63 rowY52 z11,
    fromZ 63 rowZ8 y55,
    fromY 63 rowY60 z3,
    fromZ 63 rowZ2 y61,
    fromZ 63 rowZ0 y63,
    fromZ 63 rowZ125 y66,
    fromY 63 rowY68 z123,
    fromZ 63 rowZ120 y71,
    fromY 63 rowY76 z115,
    fromZ 63 rowZ114 y77,
    fromZ 63 rowZ109 y82,
    fromY 63 rowY84 z107,
    fromZ 63 rowZ106 y85,
    fromZ 63 rowZ104 y87,
    fromY 63 rowY92 z99,
    fromZ 63 rowZ98 y93,
    fromY 63 rowY96 z95,
    fromZ 63 rowZ93 y98,
    fromY 63 rowY100 z91,
    fromZ 63 rowZ88 y103,
    fromZ 63 rowZ85 y106,
    fromY 63 rowY108 z83,
    fromZ 63 rowZ82 y109,
    fromZ 63 rowZ77 y114,
    fromY 63 rowY116 z75,
    fromZ 63 rowZ72 y119,
    fromY 63 rowY124 z67,
    fromZ 63 rowZ66 y125,
    fromZ 63 rowZ64 y127] : List (Strip pairRep 63))
private def pairs67 := ([
    fromY 67 rowY0 z67,
    fromZ 67 rowZ66 y1,
    fromZ 67 rowZ64 y3,
    fromY 67 rowY4 z63,
    fromZ 67 rowZ61 y6,
    fromZ 67 rowZ56 y11,
    fromY 67 rowY12 z55,
    fromZ 67 rowZ50 y17,
    fromY 67 rowY20 z47,
    fromZ 67 rowZ45 y22,
    fromZ 67 rowZ42 y25,
    fromZ 67 rowZ40 y27,
    fromY 67 rowY28 z39,
    fromY 67 rowY32 z35,
    fromZ 67 rowZ34 y33,
    fromY 67 rowY36 z31,
    fromZ 67 rowZ29 y38,
    fromZ 67 rowZ24 y43,
    fromY 67 rowY44 z23,
    fromZ 67 rowZ21 y46,
    fromZ 67 rowZ18 y49,
    fromY 67 rowY52 z15,
    fromZ 67 rowZ13 y54,
    fromZ 67 rowZ8 y59,
    fromY 67 rowY60 z7,
    fromZ 67 rowZ2 y65,
    fromZ 67 rowZ0 y67,
    fromY 67 rowY68 z127,
    fromZ 67 rowZ125 y70,
    fromZ 67 rowZ120 y75,
    fromY 67 rowY76 z119,
    fromZ 67 rowZ114 y81,
    fromY 67 rowY84 z111,
    fromZ 67 rowZ109 y86,
    fromZ 67 rowZ106 y89,
    fromZ 67 rowZ104 y91,
    fromY 67 rowY92 z103,
    fromY 67 rowY96 z99,
    fromZ 67 rowZ98 y97,
    fromY 67 rowY100 z95,
    fromZ 67 rowZ93 y102,
    fromZ 67 rowZ88 y107,
    fromY 67 rowY108 z87,
    fromZ 67 rowZ85 y110,
    fromZ 67 rowZ82 y113,
    fromY 67 rowY116 z79,
    fromZ 67 rowZ77 y118,
    fromZ 67 rowZ72 y123,
    fromY 67 rowY124 z71] : List (Strip pairRep 67))
private def pairs71 := ([
    fromY 71 rowY0 z71,
    fromY 71 rowY4 z67,
    fromZ 71 rowZ66 y5,
    fromZ 71 rowZ64 y7,
    fromZ 71 rowZ61 y10,
    fromY 71 rowY12 z59,
    fromZ 71 rowZ56 y15,
    fromY 71 rowY20 z51,
    fromZ 71 rowZ50 y21,
    fromZ 71 rowZ45 y26,
    fromY 71 rowY28 z43,
    fromZ 71 rowZ42 y29,
    fromZ 71 rowZ40 y31,
    fromY 71 rowY32 z39,
    fromY 71 rowY36 z35,
    fromZ 71 rowZ34 y37,
    fromZ 71 rowZ29 y42,
    fromY 71 rowY44 z27,
    fromZ 71 rowZ24 y47,
    fromZ 71 rowZ21 y50,
    fromY 71 rowY52 z19,
    fromZ 71 rowZ18 y53,
    fromZ 71 rowZ13 y58,
    fromY 71 rowY60 z11,
    fromZ 71 rowZ8 y63,
    fromY 71 rowY68 z3,
    fromZ 71 rowZ2 y69,
    fromZ 71 rowZ0 y71,
    fromZ 71 rowZ125 y74,
    fromY 71 rowY76 z123,
    fromZ 71 rowZ120 y79,
    fromY 71 rowY84 z115,
    fromZ 71 rowZ114 y85,
    fromZ 71 rowZ109 y90,
    fromY 71 rowY92 z107,
    fromZ 71 rowZ106 y93,
    fromZ 71 rowZ104 y95,
    fromY 71 rowY96 z103,
    fromY 71 rowY100 z99,
    fromZ 71 rowZ98 y101,
    fromZ 71 rowZ93 y106,
    fromY 71 rowY108 z91,
    fromZ 71 rowZ88 y111,
    fromZ 71 rowZ85 y114,
    fromY 71 rowY116 z83,
    fromZ 71 rowZ82 y117,
    fromZ 71 rowZ77 y122,
    fromY 71 rowY124 z75,
    fromZ 71 rowZ72 y127] : List (Strip pairRep 71))
private def pairs75 := ([
    fromY 75 rowY0 z75,
    fromZ 75 rowZ72 y3,
    fromY 75 rowY4 z71,
    fromZ 75 rowZ66 y9,
    fromZ 75 rowZ64 y11,
    fromY 75 rowY12 z63,
    fromZ 75 rowZ61 y14,
    fromZ 75 rowZ56 y19,
    fromY 75 rowY20 z55,
    fromZ 75 rowZ50 y25,
    fromY 75 rowY28 z47,
    fromZ 75 rowZ45 y30,
    fromY 75 rowY32 z43,
    fromZ 75 rowZ42 y33,
    fromZ 75 rowZ40 y35,
    fromY 75 rowY36 z39,
    fromZ 75 rowZ34 y41,
    fromY 75 rowY44 z31,
    fromZ 75 rowZ29 y46,
    fromZ 75 rowZ24 y51,
    fromY 75 rowY52 z23,
    fromZ 75 rowZ21 y54,
    fromZ 75 rowZ18 y57,
    fromY 75 rowY60 z15,
    fromZ 75 rowZ13 y62,
    fromZ 75 rowZ8 y67,
    fromY 75 rowY68 z7,
    fromZ 75 rowZ2 y73,
    fromZ 75 rowZ0 y75,
    fromY 75 rowY76 z127,
    fromZ 75 rowZ125 y78,
    fromZ 75 rowZ120 y83,
    fromY 75 rowY84 z119,
    fromZ 75 rowZ114 y89,
    fromY 75 rowY92 z111,
    fromZ 75 rowZ109 y94,
    fromY 75 rowY96 z107,
    fromZ 75 rowZ106 y97,
    fromZ 75 rowZ104 y99,
    fromY 75 rowY100 z103,
    fromZ 75 rowZ98 y105,
    fromY 75 rowY108 z95,
    fromZ 75 rowZ93 y110,
    fromZ 75 rowZ88 y115,
    fromY 75 rowY116 z87,
    fromZ 75 rowZ85 y118,
    fromZ 75 rowZ82 y121,
    fromY 75 rowY124 z79,
    fromZ 75 rowZ77 y126] : List (Strip pairRep 75))
private def pairs79 := ([
    fromY 79 rowY0 z79,
    fromZ 79 rowZ77 y2,
    fromY 79 rowY4 z75,
    fromZ 79 rowZ72 y7,
    fromY 79 rowY12 z67,
    fromZ 79 rowZ66 y13,
    fromZ 79 rowZ64 y15,
    fromZ 79 rowZ61 y18,
    fromY 79 rowY20 z59,
    fromZ 79 rowZ56 y23,
    fromY 79 rowY28 z51,
    fromZ 79 rowZ50 y29,
    fromY 79 rowY32 z47,
    fromZ 79 rowZ45 y34,
    fromY 79 rowY36 z43,
    fromZ 79 rowZ42 y37,
    fromZ 79 rowZ40 y39,
    fromY 79 rowY44 z35,
    fromZ 79 rowZ34 y45,
    fromZ 79 rowZ29 y50,
    fromY 79 rowY52 z27,
    fromZ 79 rowZ24 y55,
    fromZ 79 rowZ21 y58,
    fromY 79 rowY60 z19,
    fromZ 79 rowZ18 y61,
    fromZ 79 rowZ13 y66,
    fromY 79 rowY68 z11,
    fromZ 79 rowZ8 y71,
    fromY 79 rowY76 z3,
    fromZ 79 rowZ2 y77,
    fromZ 79 rowZ0 y79,
    fromZ 79 rowZ125 y82,
    fromY 79 rowY84 z123,
    fromZ 79 rowZ120 y87,
    fromY 79 rowY92 z115,
    fromZ 79 rowZ114 y93,
    fromY 79 rowY96 z111,
    fromZ 79 rowZ109 y98,
    fromY 79 rowY100 z107,
    fromZ 79 rowZ106 y101,
    fromZ 79 rowZ104 y103,
    fromY 79 rowY108 z99,
    fromZ 79 rowZ98 y109,
    fromZ 79 rowZ93 y114,
    fromY 79 rowY116 z91,
    fromZ 79 rowZ88 y119,
    fromZ 79 rowZ85 y122,
    fromY 79 rowY124 z83,
    fromZ 79 rowZ82 y125] : List (Strip pairRep 79))
private def pairs83 := ([
    fromY 83 rowY0 z83,
    fromZ 83 rowZ82 y1,
    fromY 83 rowY4 z79,
    fromZ 83 rowZ77 y6,
    fromZ 83 rowZ72 y11,
    fromY 83 rowY12 z71,
    fromZ 83 rowZ66 y17,
    fromZ 83 rowZ64 y19,
    fromY 83 rowY20 z63,
    fromZ 83 rowZ61 y22,
    fromZ 83 rowZ56 y27,
    fromY 83 rowY28 z55,
    fromY 83 rowY32 z51,
    fromZ 83 rowZ50 y33,
    fromY 83 rowY36 z47,
    fromZ 83 rowZ45 y38,
    fromZ 83 rowZ42 y41,
    fromZ 83 rowZ40 y43,
    fromY 83 rowY44 z39,
    fromZ 83 rowZ34 y49,
    fromY 83 rowY52 z31,
    fromZ 83 rowZ29 y54,
    fromZ 83 rowZ24 y59,
    fromY 83 rowY60 z23,
    fromZ 83 rowZ21 y62,
    fromZ 83 rowZ18 y65,
    fromY 83 rowY68 z15,
    fromZ 83 rowZ13 y70,
    fromZ 83 rowZ8 y75,
    fromY 83 rowY76 z7,
    fromZ 83 rowZ2 y81,
    fromZ 83 rowZ0 y83,
    fromY 83 rowY84 z127,
    fromZ 83 rowZ125 y86,
    fromZ 83 rowZ120 y91,
    fromY 83 rowY92 z119,
    fromY 83 rowY96 z115,
    fromZ 83 rowZ114 y97,
    fromY 83 rowY100 z111,
    fromZ 83 rowZ109 y102,
    fromZ 83 rowZ106 y105,
    fromZ 83 rowZ104 y107,
    fromY 83 rowY108 z103,
    fromZ 83 rowZ98 y113,
    fromY 83 rowY116 z95,
    fromZ 83 rowZ93 y118,
    fromZ 83 rowZ88 y123,
    fromY 83 rowY124 z87,
    fromZ 83 rowZ85 y126] : List (Strip pairRep 83))
private def pairs87 := ([
    fromY 87 rowY0 z87,
    fromZ 87 rowZ85 y2,
    fromY 87 rowY4 z83,
    fromZ 87 rowZ82 y5,
    fromZ 87 rowZ77 y10,
    fromY 87 rowY12 z75,
    fromZ 87 rowZ72 y15,
    fromY 87 rowY20 z67,
    fromZ 87 rowZ66 y21,
    fromZ 87 rowZ64 y23,
    fromZ 87 rowZ61 y26,
    fromY 87 rowY28 z59,
    fromZ 87 rowZ56 y31,
    fromY 87 rowY32 z55,
    fromY 87 rowY36 z51,
    fromZ 87 rowZ50 y37,
    fromZ 87 rowZ45 y42,
    fromY 87 rowY44 z43,
    fromZ 87 rowZ42 y45,
    fromZ 87 rowZ40 y47,
    fromY 87 rowY52 z35,
    fromZ 87 rowZ34 y53,
    fromZ 87 rowZ29 y58,
    fromY 87 rowY60 z27,
    fromZ 87 rowZ24 y63,
    fromZ 87 rowZ21 y66,
    fromY 87 rowY68 z19,
    fromZ 87 rowZ18 y69,
    fromZ 87 rowZ13 y74,
    fromY 87 rowY76 z11,
    fromZ 87 rowZ8 y79,
    fromY 87 rowY84 z3,
    fromZ 87 rowZ2 y85,
    fromZ 87 rowZ0 y87,
    fromZ 87 rowZ125 y90,
    fromY 87 rowY92 z123,
    fromZ 87 rowZ120 y95,
    fromY 87 rowY96 z119,
    fromY 87 rowY100 z115,
    fromZ 87 rowZ114 y101,
    fromZ 87 rowZ109 y106,
    fromY 87 rowY108 z107,
    fromZ 87 rowZ106 y109,
    fromZ 87 rowZ104 y111,
    fromY 87 rowY116 z99,
    fromZ 87 rowZ98 y117,
    fromZ 87 rowZ93 y122,
    fromY 87 rowY124 z91,
    fromZ 87 rowZ88 y127] : List (Strip pairRep 87))
private def pairs91 := ([
    fromY 91 rowY0 z91,
    fromZ 91 rowZ88 y3,
    fromY 91 rowY4 z87,
    fromZ 91 rowZ85 y6,
    fromZ 91 rowZ82 y9,
    fromY 91 rowY12 z79,
    fromZ 91 rowZ77 y14,
    fromZ 91 rowZ72 y19,
    fromY 91 rowY20 z71,
    fromZ 91 rowZ66 y25,
    fromZ 91 rowZ64 y27,
    fromY 91 rowY28 z63,
    fromZ 91 rowZ61 y30,
    fromY 91 rowY32 z59,
    fromZ 91 rowZ56 y35,
    fromY 91 rowY36 z55,
    fromZ 91 rowZ50 y41,
    fromY 91 rowY44 z47,
    fromZ 91 rowZ45 y46,
    fromZ 91 rowZ42 y49,
    fromZ 91 rowZ40 y51,
    fromY 91 rowY52 z39,
    fromZ 91 rowZ34 y57,
    fromY 91 rowY60 z31,
    fromZ 91 rowZ29 y62,
    fromZ 91 rowZ24 y67,
    fromY 91 rowY68 z23,
    fromZ 91 rowZ21 y70,
    fromZ 91 rowZ18 y73,
    fromY 91 rowY76 z15,
    fromZ 91 rowZ13 y78,
    fromZ 91 rowZ8 y83,
    fromY 91 rowY84 z7,
    fromZ 91 rowZ2 y89,
    fromZ 91 rowZ0 y91,
    fromY 91 rowY92 z127,
    fromZ 91 rowZ125 y94,
    fromY 91 rowY96 z123,
    fromZ 91 rowZ120 y99,
    fromY 91 rowY100 z119,
    fromZ 91 rowZ114 y105,
    fromY 91 rowY108 z111,
    fromZ 91 rowZ109 y110,
    fromZ 91 rowZ106 y113,
    fromZ 91 rowZ104 y115,
    fromY 91 rowY116 z103,
    fromZ 91 rowZ98 y121,
    fromY 91 rowY124 z95,
    fromZ 91 rowZ93 y126] : List (Strip pairRep 91))
private def pairs95 := ([
    fromY 95 rowY0 z95,
    fromZ 95 rowZ93 y2,
    fromY 95 rowY4 z91,
    fromZ 95 rowZ88 y7,
    fromZ 95 rowZ85 y10,
    fromY 95 rowY12 z83,
    fromZ 95 rowZ82 y13,
    fromZ 95 rowZ77 y18,
    fromY 95 rowY20 z75,
    fromZ 95 rowZ72 y23,
    fromY 95 rowY28 z67,
    fromZ 95 rowZ66 y29,
    fromZ 95 rowZ64 y31,
    fromY 95 rowY32 z63,
    fromZ 95 rowZ61 y34,
    fromY 95 rowY36 z59,
    fromZ 95 rowZ56 y39,
    fromY 95 rowY44 z51,
    fromZ 95 rowZ50 y45,
    fromZ 95 rowZ45 y50,
    fromY 95 rowY52 z43,
    fromZ 95 rowZ42 y53,
    fromZ 95 rowZ40 y55,
    fromY 95 rowY60 z35,
    fromZ 95 rowZ34 y61,
    fromZ 95 rowZ29 y66,
    fromY 95 rowY68 z27,
    fromZ 95 rowZ24 y71,
    fromZ 95 rowZ21 y74,
    fromY 95 rowY76 z19,
    fromZ 95 rowZ18 y77,
    fromZ 95 rowZ13 y82,
    fromY 95 rowY84 z11,
    fromZ 95 rowZ8 y87,
    fromY 95 rowY92 z3,
    fromZ 95 rowZ2 y93,
    fromZ 95 rowZ0 y95,
    fromY 95 rowY96 z127,
    fromZ 95 rowZ125 y98,
    fromY 95 rowY100 z123,
    fromZ 95 rowZ120 y103,
    fromY 95 rowY108 z115,
    fromZ 95 rowZ114 y109,
    fromZ 95 rowZ109 y114,
    fromY 95 rowY116 z107,
    fromZ 95 rowZ106 y117,
    fromZ 95 rowZ104 y119,
    fromY 95 rowY124 z99,
    fromZ 95 rowZ98 y125] : List (Strip pairRep 95))
private def pairs99 := ([
    fromY 99 rowY0 z99,
    fromZ 99 rowZ98 y1,
    fromY 99 rowY4 z95,
    fromZ 99 rowZ93 y6,
    fromZ 99 rowZ88 y11,
    fromY 99 rowY12 z87,
    fromZ 99 rowZ85 y14,
    fromZ 99 rowZ82 y17,
    fromY 99 rowY20 z79,
    fromZ 99 rowZ77 y22,
    fromZ 99 rowZ72 y27,
    fromY 99 rowY28 z71,
    fromY 99 rowY32 z67,
    fromZ 99 rowZ66 y33,
    fromZ 99 rowZ64 y35,
    fromY 99 rowY36 z63,
    fromZ 99 rowZ61 y38,
    fromZ 99 rowZ56 y43,
    fromY 99 rowY44 z55,
    fromZ 99 rowZ50 y49,
    fromY 99 rowY52 z47,
    fromZ 99 rowZ45 y54,
    fromZ 99 rowZ42 y57,
    fromZ 99 rowZ40 y59,
    fromY 99 rowY60 z39,
    fromZ 99 rowZ34 y65,
    fromY 99 rowY68 z31,
    fromZ 99 rowZ29 y70,
    fromZ 99 rowZ24 y75,
    fromY 99 rowY76 z23,
    fromZ 99 rowZ21 y78,
    fromZ 99 rowZ18 y81,
    fromY 99 rowY84 z15,
    fromZ 99 rowZ13 y86,
    fromZ 99 rowZ8 y91,
    fromY 99 rowY92 z7,
    fromY 99 rowY96 z3,
    fromZ 99 rowZ2 y97,
    fromZ 99 rowZ0 y99,
    fromY 99 rowY100 z127,
    fromZ 99 rowZ125 y102,
    fromZ 99 rowZ120 y107,
    fromY 99 rowY108 z119,
    fromZ 99 rowZ114 y113,
    fromY 99 rowY116 z111,
    fromZ 99 rowZ109 y118,
    fromZ 99 rowZ106 y121,
    fromZ 99 rowZ104 y123,
    fromY 99 rowY124 z103] : List (Strip pairRep 99))
private def pairs103 := ([
    fromY 103 rowY0 z103,
    fromY 103 rowY4 z99,
    fromZ 103 rowZ98 y5,
    fromZ 103 rowZ93 y10,
    fromY 103 rowY12 z91,
    fromZ 103 rowZ88 y15,
    fromZ 103 rowZ85 y18,
    fromY 103 rowY20 z83,
    fromZ 103 rowZ82 y21,
    fromZ 103 rowZ77 y26,
    fromY 103 rowY28 z75,
    fromZ 103 rowZ72 y31,
    fromY 103 rowY32 z71,
    fromY 103 rowY36 z67,
    fromZ 103 rowZ66 y37,
    fromZ 103 rowZ64 y39,
    fromZ 103 rowZ61 y42,
    fromY 103 rowY44 z59,
    fromZ 103 rowZ56 y47,
    fromY 103 rowY52 z51,
    fromZ 103 rowZ50 y53,
    fromZ 103 rowZ45 y58,
    fromY 103 rowY60 z43,
    fromZ 103 rowZ42 y61,
    fromZ 103 rowZ40 y63,
    fromY 103 rowY68 z35,
    fromZ 103 rowZ34 y69,
    fromZ 103 rowZ29 y74,
    fromY 103 rowY76 z27,
    fromZ 103 rowZ24 y79,
    fromZ 103 rowZ21 y82,
    fromY 103 rowY84 z19,
    fromZ 103 rowZ18 y85,
    fromZ 103 rowZ13 y90,
    fromY 103 rowY92 z11,
    fromZ 103 rowZ8 y95,
    fromY 103 rowY96 z7,
    fromY 103 rowY100 z3,
    fromZ 103 rowZ2 y101,
    fromZ 103 rowZ0 y103,
    fromZ 103 rowZ125 y106,
    fromY 103 rowY108 z123,
    fromZ 103 rowZ120 y111,
    fromY 103 rowY116 z115,
    fromZ 103 rowZ114 y117,
    fromZ 103 rowZ109 y122,
    fromY 103 rowY124 z107,
    fromZ 103 rowZ106 y125,
    fromZ 103 rowZ104 y127] : List (Strip pairRep 103))
private def pairs107 := ([
    fromY 107 rowY0 z107,
    fromZ 107 rowZ106 y1,
    fromZ 107 rowZ104 y3,
    fromY 107 rowY4 z103,
    fromZ 107 rowZ98 y9,
    fromY 107 rowY12 z95,
    fromZ 107 rowZ93 y14,
    fromZ 107 rowZ88 y19,
    fromY 107 rowY20 z87,
    fromZ 107 rowZ85 y22,
    fromZ 107 rowZ82 y25,
    fromY 107 rowY28 z79,
    fromZ 107 rowZ77 y30,
    fromY 107 rowY32 z75,
    fromZ 107 rowZ72 y35,
    fromY 107 rowY36 z71,
    fromZ 107 rowZ66 y41,
    fromZ 107 rowZ64 y43,
    fromY 107 rowY44 z63,
    fromZ 107 rowZ61 y46,
    fromZ 107 rowZ56 y51,
    fromY 107 rowY52 z55,
    fromZ 107 rowZ50 y57,
    fromY 107 rowY60 z47,
    fromZ 107 rowZ45 y62,
    fromZ 107 rowZ42 y65,
    fromZ 107 rowZ40 y67,
    fromY 107 rowY68 z39,
    fromZ 107 rowZ34 y73,
    fromY 107 rowY76 z31,
    fromZ 107 rowZ29 y78,
    fromZ 107 rowZ24 y83,
    fromY 107 rowY84 z23,
    fromZ 107 rowZ21 y86,
    fromZ 107 rowZ18 y89,
    fromY 107 rowY92 z15,
    fromZ 107 rowZ13 y94,
    fromY 107 rowY96 z11,
    fromZ 107 rowZ8 y99,
    fromY 107 rowY100 z7,
    fromZ 107 rowZ2 y105,
    fromZ 107 rowZ0 y107,
    fromY 107 rowY108 z127,
    fromZ 107 rowZ125 y110,
    fromZ 107 rowZ120 y115,
    fromY 107 rowY116 z119,
    fromZ 107 rowZ114 y121,
    fromY 107 rowY124 z111,
    fromZ 107 rowZ109 y126] : List (Strip pairRep 107))
private def pairs111 := ([
    fromY 111 rowY0 z111,
    fromZ 111 rowZ109 y2,
    fromY 111 rowY4 z107,
    fromZ 111 rowZ106 y5,
    fromZ 111 rowZ104 y7,
    fromY 111 rowY12 z99,
    fromZ 111 rowZ98 y13,
    fromZ 111 rowZ93 y18,
    fromY 111 rowY20 z91,
    fromZ 111 rowZ88 y23,
    fromZ 111 rowZ85 y26,
    fromY 111 rowY28 z83,
    fromZ 111 rowZ82 y29,
    fromY 111 rowY32 z79,
    fromZ 111 rowZ77 y34,
    fromY 111 rowY36 z75,
    fromZ 111 rowZ72 y39,
    fromY 111 rowY44 z67,
    fromZ 111 rowZ66 y45,
    fromZ 111 rowZ64 y47,
    fromZ 111 rowZ61 y50,
    fromY 111 rowY52 z59,
    fromZ 111 rowZ56 y55,
    fromY 111 rowY60 z51,
    fromZ 111 rowZ50 y61,
    fromZ 111 rowZ45 y66,
    fromY 111 rowY68 z43,
    fromZ 111 rowZ42 y69,
    fromZ 111 rowZ40 y71,
    fromY 111 rowY76 z35,
    fromZ 111 rowZ34 y77,
    fromZ 111 rowZ29 y82,
    fromY 111 rowY84 z27,
    fromZ 111 rowZ24 y87,
    fromZ 111 rowZ21 y90,
    fromY 111 rowY92 z19,
    fromZ 111 rowZ18 y93,
    fromY 111 rowY96 z15,
    fromZ 111 rowZ13 y98,
    fromY 111 rowY100 z11,
    fromZ 111 rowZ8 y103,
    fromY 111 rowY108 z3,
    fromZ 111 rowZ2 y109,
    fromZ 111 rowZ0 y111,
    fromZ 111 rowZ125 y114,
    fromY 111 rowY116 z123,
    fromZ 111 rowZ120 y119,
    fromY 111 rowY124 z115,
    fromZ 111 rowZ114 y125] : List (Strip pairRep 111))
private def pairs115 := ([
    fromY 115 rowY0 z115,
    fromZ 115 rowZ114 y1,
    fromY 115 rowY4 z111,
    fromZ 115 rowZ109 y6,
    fromZ 115 rowZ106 y9,
    fromZ 115 rowZ104 y11,
    fromY 115 rowY12 z103,
    fromZ 115 rowZ98 y17,
    fromY 115 rowY20 z95,
    fromZ 115 rowZ93 y22,
    fromZ 115 rowZ88 y27,
    fromY 115 rowY28 z87,
    fromZ 115 rowZ85 y30,
    fromY 115 rowY32 z83,
    fromZ 115 rowZ82 y33,
    fromY 115 rowY36 z79,
    fromZ 115 rowZ77 y38,
    fromZ 115 rowZ72 y43,
    fromY 115 rowY44 z71,
    fromZ 115 rowZ66 y49,
    fromZ 115 rowZ64 y51,
    fromY 115 rowY52 z63,
    fromZ 115 rowZ61 y54,
    fromZ 115 rowZ56 y59,
    fromY 115 rowY60 z55,
    fromZ 115 rowZ50 y65,
    fromY 115 rowY68 z47,
    fromZ 115 rowZ45 y70,
    fromZ 115 rowZ42 y73,
    fromZ 115 rowZ40 y75,
    fromY 115 rowY76 z39,
    fromZ 115 rowZ34 y81,
    fromY 115 rowY84 z31,
    fromZ 115 rowZ29 y86,
    fromZ 115 rowZ24 y91,
    fromY 115 rowY92 z23,
    fromZ 115 rowZ21 y94,
    fromY 115 rowY96 z19,
    fromZ 115 rowZ18 y97,
    fromY 115 rowY100 z15,
    fromZ 115 rowZ13 y102,
    fromZ 115 rowZ8 y107,
    fromY 115 rowY108 z7,
    fromZ 115 rowZ2 y113,
    fromZ 115 rowZ0 y115,
    fromY 115 rowY116 z127,
    fromZ 115 rowZ125 y118,
    fromZ 115 rowZ120 y123,
    fromY 115 rowY124 z119] : List (Strip pairRep 115))
private def pairs119 := ([
    fromY 119 rowY0 z119,
    fromY 119 rowY4 z115,
    fromZ 119 rowZ114 y5,
    fromZ 119 rowZ109 y10,
    fromY 119 rowY12 z107,
    fromZ 119 rowZ106 y13,
    fromZ 119 rowZ104 y15,
    fromY 119 rowY20 z99,
    fromZ 119 rowZ98 y21,
    fromZ 119 rowZ93 y26,
    fromY 119 rowY28 z91,
    fromZ 119 rowZ88 y31,
    fromY 119 rowY32 z87,
    fromZ 119 rowZ85 y34,
    fromY 119 rowY36 z83,
    fromZ 119 rowZ82 y37,
    fromZ 119 rowZ77 y42,
    fromY 119 rowY44 z75,
    fromZ 119 rowZ72 y47,
    fromY 119 rowY52 z67,
    fromZ 119 rowZ66 y53,
    fromZ 119 rowZ64 y55,
    fromZ 119 rowZ61 y58,
    fromY 119 rowY60 z59,
    fromZ 119 rowZ56 y63,
    fromY 119 rowY68 z51,
    fromZ 119 rowZ50 y69,
    fromZ 119 rowZ45 y74,
    fromY 119 rowY76 z43,
    fromZ 119 rowZ42 y77,
    fromZ 119 rowZ40 y79,
    fromY 119 rowY84 z35,
    fromZ 119 rowZ34 y85,
    fromZ 119 rowZ29 y90,
    fromY 119 rowY92 z27,
    fromZ 119 rowZ24 y95,
    fromY 119 rowY96 z23,
    fromZ 119 rowZ21 y98,
    fromY 119 rowY100 z19,
    fromZ 119 rowZ18 y101,
    fromZ 119 rowZ13 y106,
    fromY 119 rowY108 z11,
    fromZ 119 rowZ8 y111,
    fromY 119 rowY116 z3,
    fromZ 119 rowZ2 y117,
    fromZ 119 rowZ0 y119,
    fromZ 119 rowZ125 y122,
    fromY 119 rowY124 z123,
    fromZ 119 rowZ120 y127] : List (Strip pairRep 119))
private def pairs123 := ([
    fromY 123 rowY0 z123,
    fromZ 123 rowZ120 y3,
    fromY 123 rowY4 z119,
    fromZ 123 rowZ114 y9,
    fromY 123 rowY12 z111,
    fromZ 123 rowZ109 y14,
    fromZ 123 rowZ106 y17,
    fromZ 123 rowZ104 y19,
    fromY 123 rowY20 z103,
    fromZ 123 rowZ98 y25,
    fromY 123 rowY28 z95,
    fromZ 123 rowZ93 y30,
    fromY 123 rowY32 z91,
    fromZ 123 rowZ88 y35,
    fromY 123 rowY36 z87,
    fromZ 123 rowZ85 y38,
    fromZ 123 rowZ82 y41,
    fromY 123 rowY44 z79,
    fromZ 123 rowZ77 y46,
    fromZ 123 rowZ72 y51,
    fromY 123 rowY52 z71,
    fromZ 123 rowZ66 y57,
    fromZ 123 rowZ64 y59,
    fromY 123 rowY60 z63,
    fromZ 123 rowZ61 y62,
    fromZ 123 rowZ56 y67,
    fromY 123 rowY68 z55,
    fromZ 123 rowZ50 y73,
    fromY 123 rowY76 z47,
    fromZ 123 rowZ45 y78,
    fromZ 123 rowZ42 y81,
    fromZ 123 rowZ40 y83,
    fromY 123 rowY84 z39,
    fromZ 123 rowZ34 y89,
    fromY 123 rowY92 z31,
    fromZ 123 rowZ29 y94,
    fromY 123 rowY96 z27,
    fromZ 123 rowZ24 y99,
    fromY 123 rowY100 z23,
    fromZ 123 rowZ21 y102,
    fromZ 123 rowZ18 y105,
    fromY 123 rowY108 z15,
    fromZ 123 rowZ13 y110,
    fromZ 123 rowZ8 y115,
    fromY 123 rowY116 z7,
    fromZ 123 rowZ2 y121,
    fromZ 123 rowZ0 y123,
    fromY 123 rowY124 z127,
    fromZ 123 rowZ125 y126] : List (Strip pairRep 123))
private def pairs127 := ([
    fromY 127 rowY0 z127,
    fromZ 127 rowZ125 y2,
    fromY 127 rowY4 z123,
    fromZ 127 rowZ120 y7,
    fromY 127 rowY12 z115,
    fromZ 127 rowZ114 y13,
    fromZ 127 rowZ109 y18,
    fromY 127 rowY20 z107,
    fromZ 127 rowZ106 y21,
    fromZ 127 rowZ104 y23,
    fromY 127 rowY28 z99,
    fromZ 127 rowZ98 y29,
    fromY 127 rowY32 z95,
    fromZ 127 rowZ93 y34,
    fromY 127 rowY36 z91,
    fromZ 127 rowZ88 y39,
    fromZ 127 rowZ85 y42,
    fromY 127 rowY44 z83,
    fromZ 127 rowZ82 y45,
    fromZ 127 rowZ77 y50,
    fromY 127 rowY52 z75,
    fromZ 127 rowZ72 y55,
    fromY 127 rowY60 z67,
    fromZ 127 rowZ66 y61,
    fromZ 127 rowZ64 y63,
    fromZ 127 rowZ61 y66,
    fromY 127 rowY68 z59,
    fromZ 127 rowZ56 y71,
    fromY 127 rowY76 z51,
    fromZ 127 rowZ50 y77,
    fromZ 127 rowZ45 y82,
    fromY 127 rowY84 z43,
    fromZ 127 rowZ42 y85,
    fromZ 127 rowZ40 y87,
    fromY 127 rowY92 z35,
    fromZ 127 rowZ34 y93,
    fromY 127 rowY96 z31,
    fromZ 127 rowZ29 y98,
    fromY 127 rowY100 z27,
    fromZ 127 rowZ24 y103,
    fromZ 127 rowZ21 y106,
    fromY 127 rowY108 z19,
    fromZ 127 rowZ18 y109,
    fromZ 127 rowZ13 y114,
    fromY 127 rowY116 z11,
    fromZ 127 rowZ8 y119,
    fromY 127 rowY124 z3,
    fromZ 127 rowZ2 y125,
    fromZ 127 rowZ0 y127] : List (Strip pairRep 127))
private def rows3 := ([
    shiftX 3 pairs3 0x197b2763ec5d87b075febdd77ae75beb5d67ac757eadd57aa753ea5d47a874fe9dd37a674be95d27a4747e8dd17a2743e85d07a073fe7dcf79e73be75ce79c737e6dcd79a733e65cc79872fe5dcb79672be55ca794727e4dc9792723e45c879071fe3dc778e71be35c678c717e2dc578a713e25c478870fe1dc378670be15c2784707e0dc1782703e05c07807,
    shiftX 3 pairs123 0x190b015c2b0550a814c290510a013c2704d09812c2504909011c2304508810c210410801,
    shiftX 3 pairs107 0x3155eab555aa954ea9551aa153ea754da9952ea5549a9151ea3545a8950ea1541a815,
    shiftX 3 pairs91 0x3195f2b655ca994f29651ca193f2764dc9992f25649c9191f23645c8990f21641c819,
    shiftX 3 pairs75 0x196b0d5dab3556a8d4da93516a0d3da734d698d2da5349690d1da3345688d0da1341680d,
    shiftX 3 pairs67 0x195b23636c4d85b035f6bcd75ae35b6b4d65ac3576acd55aa3536a4d45a834f69cd35a634b694d25a434768cd15a2343684d05a033f67ccf59e33b674ce59c33766ccd59a333664cc59832f65ccb59632b654ca59432764cc9592323644c859031f63cc758e31b634c658c31762cc558a313624c458830f61cc358630b614c258430760cc1582303604c05803,
    shiftX 3 pairs59 0x198b115e2b4558a914e294518a113e2744d89912e2544989111e2344588910e214418811,
    shiftX 3 pairs43 0x192b055cab1552a854ca91512a053ca714d29852ca514929051ca314528850ca11412805,
    shiftX 3 pairs27 0x194b095d2b2554a894d292514a093d2724d49892d2524949091d2324548890d212414809,
    shiftX 3 pairs11 0x31d5fab755ea9d4fa9751ea1d3fa774de99d2fa5749e91d1fa3745e89d0fa1741e81d] : List (Strip sumRep 3))
private def rows7 := ([
    shiftX 7 pairs7 0x197b2763ec5d87b075febdd77ae75beb5d67ac757eadd57aa753ea5d47a874fe9dd37a674be95d27a4747e8dd17a2743e85d07a073fe7dcf79e73be75ce79c737e6dcd79a733e65cc79872fe5dcb79672be55ca794727e4dc9792723e45c879071fe3dc778e71be35c678c717e2dc578a713e25c478870fe1dc378670be15c2784707e0dc1782703e05c07807,
    shiftX 7 pairs127 0x190b015c2b0550a814c290510a013c2704d09812c2504909011c2304508810c210410801,
    shiftX 7 pairs111 0x3155eab555aa954ea9551aa153ea754da9952ea5549a9151ea3545a8950ea1541a815,
    shiftX 7 pairs95 0x3195f2b655ca994f29651ca193f2764dc9992f25649c9191f23645c8990f21641c819,
    shiftX 7 pairs79 0x196b0d5dab3556a8d4da93516a0d3da734d698d2da5349690d1da3345688d0da1341680d,
    shiftX 7 pairs71 0x195b23636c4d85b035f6bcd75ae35b6b4d65ac3576acd55aa3536a4d45a834f69cd35a634b694d25a434768cd15a2343684d05a033f67ccf59e33b674ce59c33766ccd59a333664cc59832f65ccb59632b654ca59432764cc9592323644c859031f63cc758e31b634c658c31762cc558a313624c458830f61cc358630b614c258430760cc1582303604c05803,
    shiftX 7 pairs63 0x198b115e2b4558a914e294518a113e2744d89912e2544989111e2344588910e214418811,
    shiftX 7 pairs47 0x192b055cab1552a854ca91512a053ca714d29852ca514929051ca314528850ca11412805,
    shiftX 7 pairs31 0x194b095d2b2554a894d292514a093d2724d49892d2524949091d2324548890d212414809,
    shiftX 7 pairs15 0x31d5fab755ea9d4fa9751ea1d3fa774de99d2fa5749e91d1fa3745e89d0fa1741e81d] : List (Strip sumRep 7))
private def rows11 := ([
    shiftX 11 pairs11 0x197b2763ec5d87b075febdd77ae75beb5d67ac757eadd57aa753ea5d47a874fe9dd37a674be95d27a4747e8dd17a2743e85d07a073fe7dcf79e73be75ce79c737e6dcd79a733e65cc79872fe5dcb79672be55ca794727e4dc9792723e45c879071fe3dc778e71be35c678c717e2dc578a713e25c478870fe1dc378670be15c2784707e0dc1782703e05c07807,
    shiftX 11 pairs3 0x190b015c2b0550a814c290510a013c2704d09812c2504909011c2304508810c210410801,
    shiftX 11 pairs115 0x3155eab555aa954ea9551aa153ea754da9952ea5549a9151ea3545a8950ea1541a815,
    shiftX 11 pairs99 0x3195f2b655ca994f29651ca193f2764dc9992f25649c9191f23645c8990f21641c819,
    shiftX 11 pairs83 0x196b0d5dab3556a8d4da93516a0d3da734d698d2da5349690d1da3345688d0da1341680d,
    shiftX 11 pairs75 0x195b23636c4d85b035f6bcd75ae35b6b4d65ac3576acd55aa3536a4d45a834f69cd35a634b694d25a434768cd15a2343684d05a033f67ccf59e33b674ce59c33766ccd59a333664cc59832f65ccb59632b654ca59432764cc9592323644c859031f63cc758e31b634c658c31762cc558a313624c458830f61cc358630b614c258430760cc1582303604c05803,
    shiftX 11 pairs67 0x198b115e2b4558a914e294518a113e2744d89912e2544989111e2344588910e214418811,
    shiftX 11 pairs51 0x192b055cab1552a854ca91512a053ca714d29852ca514929051ca314528850ca11412805,
    shiftX 11 pairs35 0x194b095d2b2554a894d292514a093d2724d49892d2524949091d2324548890d212414809,
    shiftX 11 pairs19 0x31d5fab755ea9d4fa9751ea1d3fa774de99d2fa5749e91d1fa3745e89d0fa1741e81d] : List (Strip sumRep 11))
private def rows15 := ([
    shiftX 15 pairs15 0x197b2763ec5d87b075febdd77ae75beb5d67ac757eadd57aa753ea5d47a874fe9dd37a674be95d27a4747e8dd17a2743e85d07a073fe7dcf79e73be75ce79c737e6dcd79a733e65cc79872fe5dcb79672be55ca794727e4dc9792723e45c879071fe3dc778e71be35c678c717e2dc578a713e25c478870fe1dc378670be15c2784707e0dc1782703e05c07807,
    shiftX 15 pairs7 0x190b015c2b0550a814c290510a013c2704d09812c2504909011c2304508810c210410801,
    shiftX 15 pairs119 0x3155eab555aa954ea9551aa153ea754da9952ea5549a9151ea3545a8950ea1541a815,
    shiftX 15 pairs103 0x3195f2b655ca994f29651ca193f2764dc9992f25649c9191f23645c8990f21641c819,
    shiftX 15 pairs87 0x196b0d5dab3556a8d4da93516a0d3da734d698d2da5349690d1da3345688d0da1341680d,
    shiftX 15 pairs79 0x195b23636c4d85b035f6bcd75ae35b6b4d65ac3576acd55aa3536a4d45a834f69cd35a634b694d25a434768cd15a2343684d05a033f67ccf59e33b674ce59c33766ccd59a333664cc59832f65ccb59632b654ca59432764cc9592323644c859031f63cc758e31b634c658c31762cc558a313624c458830f61cc358630b614c258430760cc1582303604c05803,
    shiftX 15 pairs71 0x198b115e2b4558a914e294518a113e2744d89912e2544989111e2344588910e214418811,
    shiftX 15 pairs55 0x192b055cab1552a854ca91512a053ca714d29852ca514929051ca314528850ca11412805,
    shiftX 15 pairs39 0x194b095d2b2554a894d292514a093d2724d49892d2524949091d2324548890d212414809,
    shiftX 15 pairs23 0x31d5fab755ea9d4fa9751ea1d3fa774de99d2fa5749e91d1fa3745e89d0fa1741e81d] : List (Strip sumRep 15))
private def rows19 := ([
    shiftX 19 pairs19 0x197b2763ec5d87b075febdd77ae75beb5d67ac757eadd57aa753ea5d47a874fe9dd37a674be95d27a4747e8dd17a2743e85d07a073fe7dcf79e73be75ce79c737e6dcd79a733e65cc79872fe5dcb79672be55ca794727e4dc9792723e45c879071fe3dc778e71be35c678c717e2dc578a713e25c478870fe1dc378670be15c2784707e0dc1782703e05c07807,
    shiftX 19 pairs11 0x190b015c2b0550a814c290510a013c2704d09812c2504909011c2304508810c210410801,
    shiftX 19 pairs123 0x3155eab555aa954ea9551aa153ea754da9952ea5549a9151ea3545a8950ea1541a815,
    shiftX 19 pairs107 0x3195f2b655ca994f29651ca193f2764dc9992f25649c9191f23645c8990f21641c819,
    shiftX 19 pairs91 0x196b0d5dab3556a8d4da93516a0d3da734d698d2da5349690d1da3345688d0da1341680d,
    shiftX 19 pairs83 0x195b23636c4d85b035f6bcd75ae35b6b4d65ac3576acd55aa3536a4d45a834f69cd35a634b694d25a434768cd15a2343684d05a033f67ccf59e33b674ce59c33766ccd59a333664cc59832f65ccb59632b654ca59432764cc9592323644c859031f63cc758e31b634c658c31762cc558a313624c458830f61cc358630b614c258430760cc1582303604c05803,
    shiftX 19 pairs75 0x198b115e2b4558a914e294518a113e2744d89912e2544989111e2344588910e214418811,
    shiftX 19 pairs59 0x192b055cab1552a854ca91512a053ca714d29852ca514929051ca314528850ca11412805,
    shiftX 19 pairs43 0x194b095d2b2554a894d292514a093d2724d49892d2524949091d2324548890d212414809,
    shiftX 19 pairs27 0x31d5fab755ea9d4fa9751ea1d3fa774de99d2fa5749e91d1fa3745e89d0fa1741e81d] : List (Strip sumRep 19))
private def rows23 := ([
    shiftX 23 pairs23 0x197b2763ec5d87b075febdd77ae75beb5d67ac757eadd57aa753ea5d47a874fe9dd37a674be95d27a4747e8dd17a2743e85d07a073fe7dcf79e73be75ce79c737e6dcd79a733e65cc79872fe5dcb79672be55ca794727e4dc9792723e45c879071fe3dc778e71be35c678c717e2dc578a713e25c478870fe1dc378670be15c2784707e0dc1782703e05c07807,
    shiftX 23 pairs15 0x190b015c2b0550a814c290510a013c2704d09812c2504909011c2304508810c210410801,
    shiftX 23 pairs127 0x3155eab555aa954ea9551aa153ea754da9952ea5549a9151ea3545a8950ea1541a815,
    shiftX 23 pairs111 0x3195f2b655ca994f29651ca193f2764dc9992f25649c9191f23645c8990f21641c819,
    shiftX 23 pairs95 0x196b0d5dab3556a8d4da93516a0d3da734d698d2da5349690d1da3345688d0da1341680d,
    shiftX 23 pairs87 0x195b23636c4d85b035f6bcd75ae35b6b4d65ac3576acd55aa3536a4d45a834f69cd35a634b694d25a434768cd15a2343684d05a033f67ccf59e33b674ce59c33766ccd59a333664cc59832f65ccb59632b654ca59432764cc9592323644c859031f63cc758e31b634c658c31762cc558a313624c458830f61cc358630b614c258430760cc1582303604c05803,
    shiftX 23 pairs79 0x198b115e2b4558a914e294518a113e2744d89912e2544989111e2344588910e214418811,
    shiftX 23 pairs63 0x192b055cab1552a854ca91512a053ca714d29852ca514929051ca314528850ca11412805,
    shiftX 23 pairs47 0x194b095d2b2554a894d292514a093d2724d49892d2524949091d2324548890d212414809,
    shiftX 23 pairs31 0x31d5fab755ea9d4fa9751ea1d3fa774de99d2fa5749e91d1fa3745e89d0fa1741e81d] : List (Strip sumRep 23))
private def rows27 := ([
    shiftX 27 pairs27 0x197b2763ec5d87b075febdd77ae75beb5d67ac757eadd57aa753ea5d47a874fe9dd37a674be95d27a4747e8dd17a2743e85d07a073fe7dcf79e73be75ce79c737e6dcd79a733e65cc79872fe5dcb79672be55ca794727e4dc9792723e45c879071fe3dc778e71be35c678c717e2dc578a713e25c478870fe1dc378670be15c2784707e0dc1782703e05c07807,
    shiftX 27 pairs19 0x190b015c2b0550a814c290510a013c2704d09812c2504909011c2304508810c210410801,
    shiftX 27 pairs3 0x3155eab555aa954ea9551aa153ea754da9952ea5549a9151ea3545a8950ea1541a815,
    shiftX 27 pairs115 0x3195f2b655ca994f29651ca193f2764dc9992f25649c9191f23645c8990f21641c819,
    shiftX 27 pairs99 0x196b0d5dab3556a8d4da93516a0d3da734d698d2da5349690d1da3345688d0da1341680d,
    shiftX 27 pairs91 0x195b23636c4d85b035f6bcd75ae35b6b4d65ac3576acd55aa3536a4d45a834f69cd35a634b694d25a434768cd15a2343684d05a033f67ccf59e33b674ce59c33766ccd59a333664cc59832f65ccb59632b654ca59432764cc9592323644c859031f63cc758e31b634c658c31762cc558a313624c458830f61cc358630b614c258430760cc1582303604c05803,
    shiftX 27 pairs83 0x198b115e2b4558a914e294518a113e2744d89912e2544989111e2344588910e214418811,
    shiftX 27 pairs67 0x192b055cab1552a854ca91512a053ca714d29852ca514929051ca314528850ca11412805,
    shiftX 27 pairs51 0x194b095d2b2554a894d292514a093d2724d49892d2524949091d2324548890d212414809,
    shiftX 27 pairs35 0x31d5fab755ea9d4fa9751ea1d3fa774de99d2fa5749e91d1fa3745e89d0fa1741e81d] : List (Strip sumRep 27))
private def rows31 := ([
    shiftX 31 pairs31 0x197b2763ec5d87b075febdd77ae75beb5d67ac757eadd57aa753ea5d47a874fe9dd37a674be95d27a4747e8dd17a2743e85d07a073fe7dcf79e73be75ce79c737e6dcd79a733e65cc79872fe5dcb79672be55ca794727e4dc9792723e45c879071fe3dc778e71be35c678c717e2dc578a713e25c478870fe1dc378670be15c2784707e0dc1782703e05c07807,
    shiftX 31 pairs23 0x190b015c2b0550a814c290510a013c2704d09812c2504909011c2304508810c210410801,
    shiftX 31 pairs7 0x3155eab555aa954ea9551aa153ea754da9952ea5549a9151ea3545a8950ea1541a815,
    shiftX 31 pairs119 0x3195f2b655ca994f29651ca193f2764dc9992f25649c9191f23645c8990f21641c819,
    shiftX 31 pairs103 0x196b0d5dab3556a8d4da93516a0d3da734d698d2da5349690d1da3345688d0da1341680d,
    shiftX 31 pairs95 0x195b23636c4d85b035f6bcd75ae35b6b4d65ac3576acd55aa3536a4d45a834f69cd35a634b694d25a434768cd15a2343684d05a033f67ccf59e33b674ce59c33766ccd59a333664cc59832f65ccb59632b654ca59432764cc9592323644c859031f63cc758e31b634c658c31762cc558a313624c458830f61cc358630b614c258430760cc1582303604c05803,
    shiftX 31 pairs87 0x198b115e2b4558a914e294518a113e2744d89912e2544989111e2344588910e214418811,
    shiftX 31 pairs71 0x192b055cab1552a854ca91512a053ca714d29852ca514929051ca314528850ca11412805,
    shiftX 31 pairs55 0x194b095d2b2554a894d292514a093d2724d49892d2524949091d2324548890d212414809,
    shiftX 31 pairs39 0x31d5fab755ea9d4fa9751ea1d3fa774de99d2fa5749e91d1fa3745e89d0fa1741e81d] : List (Strip sumRep 31))
private def rows35 := ([
    shiftX 35 pairs35 0x197b2763ec5d87b075febdd77ae75beb5d67ac757eadd57aa753ea5d47a874fe9dd37a674be95d27a4747e8dd17a2743e85d07a073fe7dcf79e73be75ce79c737e6dcd79a733e65cc79872fe5dcb79672be55ca794727e4dc9792723e45c879071fe3dc778e71be35c678c717e2dc578a713e25c478870fe1dc378670be15c2784707e0dc1782703e05c07807,
    shiftX 35 pairs27 0x190b015c2b0550a814c290510a013c2704d09812c2504909011c2304508810c210410801,
    shiftX 35 pairs11 0x3155eab555aa954ea9551aa153ea754da9952ea5549a9151ea3545a8950ea1541a815,
    shiftX 35 pairs123 0x3195f2b655ca994f29651ca193f2764dc9992f25649c9191f23645c8990f21641c819,
    shiftX 35 pairs107 0x196b0d5dab3556a8d4da93516a0d3da734d698d2da5349690d1da3345688d0da1341680d,
    shiftX 35 pairs99 0x195b23636c4d85b035f6bcd75ae35b6b4d65ac3576acd55aa3536a4d45a834f69cd35a634b694d25a434768cd15a2343684d05a033f67ccf59e33b674ce59c33766ccd59a333664cc59832f65ccb59632b654ca59432764cc9592323644c859031f63cc758e31b634c658c31762cc558a313624c458830f61cc358630b614c258430760cc1582303604c05803,
    shiftX 35 pairs91 0x198b115e2b4558a914e294518a113e2744d89912e2544989111e2344588910e214418811,
    shiftX 35 pairs75 0x192b055cab1552a854ca91512a053ca714d29852ca514929051ca314528850ca11412805,
    shiftX 35 pairs59 0x194b095d2b2554a894d292514a093d2724d49892d2524949091d2324548890d212414809,
    shiftX 35 pairs43 0x31d5fab755ea9d4fa9751ea1d3fa774de99d2fa5749e91d1fa3745e89d0fa1741e81d] : List (Strip sumRep 35))
private def rows39 := ([
    shiftX 39 pairs39 0x197b2763ec5d87b075febdd77ae75beb5d67ac757eadd57aa753ea5d47a874fe9dd37a674be95d27a4747e8dd17a2743e85d07a073fe7dcf79e73be75ce79c737e6dcd79a733e65cc79872fe5dcb79672be55ca794727e4dc9792723e45c879071fe3dc778e71be35c678c717e2dc578a713e25c478870fe1dc378670be15c2784707e0dc1782703e05c07807,
    shiftX 39 pairs31 0x190b015c2b0550a814c290510a013c2704d09812c2504909011c2304508810c210410801,
    shiftX 39 pairs15 0x3155eab555aa954ea9551aa153ea754da9952ea5549a9151ea3545a8950ea1541a815,
    shiftX 39 pairs127 0x3195f2b655ca994f29651ca193f2764dc9992f25649c9191f23645c8990f21641c819,
    shiftX 39 pairs111 0x196b0d5dab3556a8d4da93516a0d3da734d698d2da5349690d1da3345688d0da1341680d,
    shiftX 39 pairs103 0x195b23636c4d85b035f6bcd75ae35b6b4d65ac3576acd55aa3536a4d45a834f69cd35a634b694d25a434768cd15a2343684d05a033f67ccf59e33b674ce59c33766ccd59a333664cc59832f65ccb59632b654ca59432764cc9592323644c859031f63cc758e31b634c658c31762cc558a313624c458830f61cc358630b614c258430760cc1582303604c05803,
    shiftX 39 pairs95 0x198b115e2b4558a914e294518a113e2744d89912e2544989111e2344588910e214418811,
    shiftX 39 pairs79 0x192b055cab1552a854ca91512a053ca714d29852ca514929051ca314528850ca11412805,
    shiftX 39 pairs63 0x194b095d2b2554a894d292514a093d2724d49892d2524949091d2324548890d212414809,
    shiftX 39 pairs47 0x31d5fab755ea9d4fa9751ea1d3fa774de99d2fa5749e91d1fa3745e89d0fa1741e81d] : List (Strip sumRep 39))
private def rows43 := ([
    shiftX 43 pairs43 0x197b2763ec5d87b075febdd77ae75beb5d67ac757eadd57aa753ea5d47a874fe9dd37a674be95d27a4747e8dd17a2743e85d07a073fe7dcf79e73be75ce79c737e6dcd79a733e65cc79872fe5dcb79672be55ca794727e4dc9792723e45c879071fe3dc778e71be35c678c717e2dc578a713e25c478870fe1dc378670be15c2784707e0dc1782703e05c07807,
    shiftX 43 pairs35 0x190b015c2b0550a814c290510a013c2704d09812c2504909011c2304508810c210410801,
    shiftX 43 pairs19 0x3155eab555aa954ea9551aa153ea754da9952ea5549a9151ea3545a8950ea1541a815,
    shiftX 43 pairs3 0x3195f2b655ca994f29651ca193f2764dc9992f25649c9191f23645c8990f21641c819,
    shiftX 43 pairs115 0x196b0d5dab3556a8d4da93516a0d3da734d698d2da5349690d1da3345688d0da1341680d,
    shiftX 43 pairs107 0x195b23636c4d85b035f6bcd75ae35b6b4d65ac3576acd55aa3536a4d45a834f69cd35a634b694d25a434768cd15a2343684d05a033f67ccf59e33b674ce59c33766ccd59a333664cc59832f65ccb59632b654ca59432764cc9592323644c859031f63cc758e31b634c658c31762cc558a313624c458830f61cc358630b614c258430760cc1582303604c05803,
    shiftX 43 pairs99 0x198b115e2b4558a914e294518a113e2744d89912e2544989111e2344588910e214418811,
    shiftX 43 pairs83 0x192b055cab1552a854ca91512a053ca714d29852ca514929051ca314528850ca11412805,
    shiftX 43 pairs67 0x194b095d2b2554a894d292514a093d2724d49892d2524949091d2324548890d212414809,
    shiftX 43 pairs51 0x31d5fab755ea9d4fa9751ea1d3fa774de99d2fa5749e91d1fa3745e89d0fa1741e81d] : List (Strip sumRep 43))
private def rows47 := ([
    shiftX 47 pairs47 0x197b2763ec5d87b075febdd77ae75beb5d67ac757eadd57aa753ea5d47a874fe9dd37a674be95d27a4747e8dd17a2743e85d07a073fe7dcf79e73be75ce79c737e6dcd79a733e65cc79872fe5dcb79672be55ca794727e4dc9792723e45c879071fe3dc778e71be35c678c717e2dc578a713e25c478870fe1dc378670be15c2784707e0dc1782703e05c07807,
    shiftX 47 pairs39 0x190b015c2b0550a814c290510a013c2704d09812c2504909011c2304508810c210410801,
    shiftX 47 pairs23 0x3155eab555aa954ea9551aa153ea754da9952ea5549a9151ea3545a8950ea1541a815,
    shiftX 47 pairs7 0x3195f2b655ca994f29651ca193f2764dc9992f25649c9191f23645c8990f21641c819,
    shiftX 47 pairs119 0x196b0d5dab3556a8d4da93516a0d3da734d698d2da5349690d1da3345688d0da1341680d,
    shiftX 47 pairs111 0x195b23636c4d85b035f6bcd75ae35b6b4d65ac3576acd55aa3536a4d45a834f69cd35a634b694d25a434768cd15a2343684d05a033f67ccf59e33b674ce59c33766ccd59a333664cc59832f65ccb59632b654ca59432764cc9592323644c859031f63cc758e31b634c658c31762cc558a313624c458830f61cc358630b614c258430760cc1582303604c05803,
    shiftX 47 pairs103 0x198b115e2b4558a914e294518a113e2744d89912e2544989111e2344588910e214418811,
    shiftX 47 pairs87 0x192b055cab1552a854ca91512a053ca714d29852ca514929051ca314528850ca11412805,
    shiftX 47 pairs71 0x194b095d2b2554a894d292514a093d2724d49892d2524949091d2324548890d212414809,
    shiftX 47 pairs55 0x31d5fab755ea9d4fa9751ea1d3fa774de99d2fa5749e91d1fa3745e89d0fa1741e81d] : List (Strip sumRep 47))
private def rows51 := ([
    shiftX 51 pairs51 0x197b2763ec5d87b075febdd77ae75beb5d67ac757eadd57aa753ea5d47a874fe9dd37a674be95d27a4747e8dd17a2743e85d07a073fe7dcf79e73be75ce79c737e6dcd79a733e65cc79872fe5dcb79672be55ca794727e4dc9792723e45c879071fe3dc778e71be35c678c717e2dc578a713e25c478870fe1dc378670be15c2784707e0dc1782703e05c07807,
    shiftX 51 pairs43 0x190b015c2b0550a814c290510a013c2704d09812c2504909011c2304508810c210410801,
    shiftX 51 pairs27 0x3155eab555aa954ea9551aa153ea754da9952ea5549a9151ea3545a8950ea1541a815,
    shiftX 51 pairs11 0x3195f2b655ca994f29651ca193f2764dc9992f25649c9191f23645c8990f21641c819,
    shiftX 51 pairs123 0x196b0d5dab3556a8d4da93516a0d3da734d698d2da5349690d1da3345688d0da1341680d,
    shiftX 51 pairs115 0x195b23636c4d85b035f6bcd75ae35b6b4d65ac3576acd55aa3536a4d45a834f69cd35a634b694d25a434768cd15a2343684d05a033f67ccf59e33b674ce59c33766ccd59a333664cc59832f65ccb59632b654ca59432764cc9592323644c859031f63cc758e31b634c658c31762cc558a313624c458830f61cc358630b614c258430760cc1582303604c05803,
    shiftX 51 pairs107 0x198b115e2b4558a914e294518a113e2744d89912e2544989111e2344588910e214418811,
    shiftX 51 pairs91 0x192b055cab1552a854ca91512a053ca714d29852ca514929051ca314528850ca11412805,
    shiftX 51 pairs75 0x194b095d2b2554a894d292514a093d2724d49892d2524949091d2324548890d212414809,
    shiftX 51 pairs59 0x31d5fab755ea9d4fa9751ea1d3fa774de99d2fa5749e91d1fa3745e89d0fa1741e81d] : List (Strip sumRep 51))
private def rows55 := ([
    shiftX 55 pairs55 0x197b2763ec5d87b075febdd77ae75beb5d67ac757eadd57aa753ea5d47a874fe9dd37a674be95d27a4747e8dd17a2743e85d07a073fe7dcf79e73be75ce79c737e6dcd79a733e65cc79872fe5dcb79672be55ca794727e4dc9792723e45c879071fe3dc778e71be35c678c717e2dc578a713e25c478870fe1dc378670be15c2784707e0dc1782703e05c07807,
    shiftX 55 pairs47 0x190b015c2b0550a814c290510a013c2704d09812c2504909011c2304508810c210410801,
    shiftX 55 pairs31 0x3155eab555aa954ea9551aa153ea754da9952ea5549a9151ea3545a8950ea1541a815,
    shiftX 55 pairs15 0x3195f2b655ca994f29651ca193f2764dc9992f25649c9191f23645c8990f21641c819,
    shiftX 55 pairs127 0x196b0d5dab3556a8d4da93516a0d3da734d698d2da5349690d1da3345688d0da1341680d,
    shiftX 55 pairs119 0x195b23636c4d85b035f6bcd75ae35b6b4d65ac3576acd55aa3536a4d45a834f69cd35a634b694d25a434768cd15a2343684d05a033f67ccf59e33b674ce59c33766ccd59a333664cc59832f65ccb59632b654ca59432764cc9592323644c859031f63cc758e31b634c658c31762cc558a313624c458830f61cc358630b614c258430760cc1582303604c05803,
    shiftX 55 pairs111 0x198b115e2b4558a914e294518a113e2744d89912e2544989111e2344588910e214418811,
    shiftX 55 pairs95 0x192b055cab1552a854ca91512a053ca714d29852ca514929051ca314528850ca11412805,
    shiftX 55 pairs79 0x194b095d2b2554a894d292514a093d2724d49892d2524949091d2324548890d212414809,
    shiftX 55 pairs63 0x31d5fab755ea9d4fa9751ea1d3fa774de99d2fa5749e91d1fa3745e89d0fa1741e81d] : List (Strip sumRep 55))
private def rows59 := ([
    shiftX 59 pairs59 0x197b2763ec5d87b075febdd77ae75beb5d67ac757eadd57aa753ea5d47a874fe9dd37a674be95d27a4747e8dd17a2743e85d07a073fe7dcf79e73be75ce79c737e6dcd79a733e65cc79872fe5dcb79672be55ca794727e4dc9792723e45c879071fe3dc778e71be35c678c717e2dc578a713e25c478870fe1dc378670be15c2784707e0dc1782703e05c07807,
    shiftX 59 pairs51 0x190b015c2b0550a814c290510a013c2704d09812c2504909011c2304508810c210410801,
    shiftX 59 pairs35 0x3155eab555aa954ea9551aa153ea754da9952ea5549a9151ea3545a8950ea1541a815,
    shiftX 59 pairs19 0x3195f2b655ca994f29651ca193f2764dc9992f25649c9191f23645c8990f21641c819,
    shiftX 59 pairs3 0x196b0d5dab3556a8d4da93516a0d3da734d698d2da5349690d1da3345688d0da1341680d,
    shiftX 59 pairs123 0x195b23636c4d85b035f6bcd75ae35b6b4d65ac3576acd55aa3536a4d45a834f69cd35a634b694d25a434768cd15a2343684d05a033f67ccf59e33b674ce59c33766ccd59a333664cc59832f65ccb59632b654ca59432764cc9592323644c859031f63cc758e31b634c658c31762cc558a313624c458830f61cc358630b614c258430760cc1582303604c05803,
    shiftX 59 pairs115 0x198b115e2b4558a914e294518a113e2744d89912e2544989111e2344588910e214418811,
    shiftX 59 pairs99 0x192b055cab1552a854ca91512a053ca714d29852ca514929051ca314528850ca11412805,
    shiftX 59 pairs83 0x194b095d2b2554a894d292514a093d2724d49892d2524949091d2324548890d212414809,
    shiftX 59 pairs67 0x31d5fab755ea9d4fa9751ea1d3fa774de99d2fa5749e91d1fa3745e89d0fa1741e81d] : List (Strip sumRep 59))
private def rows63 := ([
    shiftX 63 pairs63 0x197b2763ec5d87b075febdd77ae75beb5d67ac757eadd57aa753ea5d47a874fe9dd37a674be95d27a4747e8dd17a2743e85d07a073fe7dcf79e73be75ce79c737e6dcd79a733e65cc79872fe5dcb79672be55ca794727e4dc9792723e45c879071fe3dc778e71be35c678c717e2dc578a713e25c478870fe1dc378670be15c2784707e0dc1782703e05c07807,
    shiftX 63 pairs55 0x190b015c2b0550a814c290510a013c2704d09812c2504909011c2304508810c210410801,
    shiftX 63 pairs39 0x3155eab555aa954ea9551aa153ea754da9952ea5549a9151ea3545a8950ea1541a815,
    shiftX 63 pairs23 0x3195f2b655ca994f29651ca193f2764dc9992f25649c9191f23645c8990f21641c819,
    shiftX 63 pairs7 0x196b0d5dab3556a8d4da93516a0d3da734d698d2da5349690d1da3345688d0da1341680d,
    shiftX 63 pairs127 0x195b23636c4d85b035f6bcd75ae35b6b4d65ac3576acd55aa3536a4d45a834f69cd35a634b694d25a434768cd15a2343684d05a033f67ccf59e33b674ce59c33766ccd59a333664cc59832f65ccb59632b654ca59432764cc9592323644c859031f63cc758e31b634c658c31762cc558a313624c458830f61cc358630b614c258430760cc1582303604c05803,
    shiftX 63 pairs119 0x198b115e2b4558a914e294518a113e2744d89912e2544989111e2344588910e214418811,
    shiftX 63 pairs103 0x192b055cab1552a854ca91512a053ca714d29852ca514929051ca314528850ca11412805,
    shiftX 63 pairs87 0x194b095d2b2554a894d292514a093d2724d49892d2524949091d2324548890d212414809,
    shiftX 63 pairs71 0x31d5fab755ea9d4fa9751ea1d3fa774de99d2fa5749e91d1fa3745e89d0fa1741e81d] : List (Strip sumRep 63))
private def rows67 := ([
    shiftX 67 pairs67 0x197b2763ec5d87b075febdd77ae75beb5d67ac757eadd57aa753ea5d47a874fe9dd37a674be95d27a4747e8dd17a2743e85d07a073fe7dcf79e73be75ce79c737e6dcd79a733e65cc79872fe5dcb79672be55ca794727e4dc9792723e45c879071fe3dc778e71be35c678c717e2dc578a713e25c478870fe1dc378670be15c2784707e0dc1782703e05c07807,
    shiftX 67 pairs59 0x190b015c2b0550a814c290510a013c2704d09812c2504909011c2304508810c210410801,
    shiftX 67 pairs43 0x3155eab555aa954ea9551aa153ea754da9952ea5549a9151ea3545a8950ea1541a815,
    shiftX 67 pairs27 0x3195f2b655ca994f29651ca193f2764dc9992f25649c9191f23645c8990f21641c819,
    shiftX 67 pairs11 0x196b0d5dab3556a8d4da93516a0d3da734d698d2da5349690d1da3345688d0da1341680d,
    shiftX 67 pairs3 0x195b23636c4d85b035f6bcd75ae35b6b4d65ac3576acd55aa3536a4d45a834f69cd35a634b694d25a434768cd15a2343684d05a033f67ccf59e33b674ce59c33766ccd59a333664cc59832f65ccb59632b654ca59432764cc9592323644c859031f63cc758e31b634c658c31762cc558a313624c458830f61cc358630b614c258430760cc1582303604c05803,
    shiftX 67 pairs123 0x198b115e2b4558a914e294518a113e2744d89912e2544989111e2344588910e214418811,
    shiftX 67 pairs107 0x192b055cab1552a854ca91512a053ca714d29852ca514929051ca314528850ca11412805,
    shiftX 67 pairs91 0x194b095d2b2554a894d292514a093d2724d49892d2524949091d2324548890d212414809,
    shiftX 67 pairs75 0x31d5fab755ea9d4fa9751ea1d3fa774de99d2fa5749e91d1fa3745e89d0fa1741e81d] : List (Strip sumRep 67))
private def rows71 := ([
    shiftX 71 pairs71 0x197b2763ec5d87b075febdd77ae75beb5d67ac757eadd57aa753ea5d47a874fe9dd37a674be95d27a4747e8dd17a2743e85d07a073fe7dcf79e73be75ce79c737e6dcd79a733e65cc79872fe5dcb79672be55ca794727e4dc9792723e45c879071fe3dc778e71be35c678c717e2dc578a713e25c478870fe1dc378670be15c2784707e0dc1782703e05c07807,
    shiftX 71 pairs63 0x190b015c2b0550a814c290510a013c2704d09812c2504909011c2304508810c210410801,
    shiftX 71 pairs47 0x3155eab555aa954ea9551aa153ea754da9952ea5549a9151ea3545a8950ea1541a815,
    shiftX 71 pairs31 0x3195f2b655ca994f29651ca193f2764dc9992f25649c9191f23645c8990f21641c819,
    shiftX 71 pairs15 0x196b0d5dab3556a8d4da93516a0d3da734d698d2da5349690d1da3345688d0da1341680d,
    shiftX 71 pairs7 0x195b23636c4d85b035f6bcd75ae35b6b4d65ac3576acd55aa3536a4d45a834f69cd35a634b694d25a434768cd15a2343684d05a033f67ccf59e33b674ce59c33766ccd59a333664cc59832f65ccb59632b654ca59432764cc9592323644c859031f63cc758e31b634c658c31762cc558a313624c458830f61cc358630b614c258430760cc1582303604c05803,
    shiftX 71 pairs127 0x198b115e2b4558a914e294518a113e2744d89912e2544989111e2344588910e214418811,
    shiftX 71 pairs111 0x192b055cab1552a854ca91512a053ca714d29852ca514929051ca314528850ca11412805,
    shiftX 71 pairs95 0x194b095d2b2554a894d292514a093d2724d49892d2524949091d2324548890d212414809,
    shiftX 71 pairs79 0x31d5fab755ea9d4fa9751ea1d3fa774de99d2fa5749e91d1fa3745e89d0fa1741e81d] : List (Strip sumRep 71))
private def rows75 := ([
    shiftX 75 pairs75 0x197b2763ec5d87b075febdd77ae75beb5d67ac757eadd57aa753ea5d47a874fe9dd37a674be95d27a4747e8dd17a2743e85d07a073fe7dcf79e73be75ce79c737e6dcd79a733e65cc79872fe5dcb79672be55ca794727e4dc9792723e45c879071fe3dc778e71be35c678c717e2dc578a713e25c478870fe1dc378670be15c2784707e0dc1782703e05c07807,
    shiftX 75 pairs67 0x190b015c2b0550a814c290510a013c2704d09812c2504909011c2304508810c210410801,
    shiftX 75 pairs51 0x3155eab555aa954ea9551aa153ea754da9952ea5549a9151ea3545a8950ea1541a815,
    shiftX 75 pairs35 0x3195f2b655ca994f29651ca193f2764dc9992f25649c9191f23645c8990f21641c819,
    shiftX 75 pairs19 0x196b0d5dab3556a8d4da93516a0d3da734d698d2da5349690d1da3345688d0da1341680d,
    shiftX 75 pairs11 0x195b23636c4d85b035f6bcd75ae35b6b4d65ac3576acd55aa3536a4d45a834f69cd35a634b694d25a434768cd15a2343684d05a033f67ccf59e33b674ce59c33766ccd59a333664cc59832f65ccb59632b654ca59432764cc9592323644c859031f63cc758e31b634c658c31762cc558a313624c458830f61cc358630b614c258430760cc1582303604c05803,
    shiftX 75 pairs3 0x198b115e2b4558a914e294518a113e2744d89912e2544989111e2344588910e214418811,
    shiftX 75 pairs115 0x192b055cab1552a854ca91512a053ca714d29852ca514929051ca314528850ca11412805,
    shiftX 75 pairs99 0x194b095d2b2554a894d292514a093d2724d49892d2524949091d2324548890d212414809,
    shiftX 75 pairs83 0x31d5fab755ea9d4fa9751ea1d3fa774de99d2fa5749e91d1fa3745e89d0fa1741e81d] : List (Strip sumRep 75))
private def rows79 := ([
    shiftX 79 pairs79 0x197b2763ec5d87b075febdd77ae75beb5d67ac757eadd57aa753ea5d47a874fe9dd37a674be95d27a4747e8dd17a2743e85d07a073fe7dcf79e73be75ce79c737e6dcd79a733e65cc79872fe5dcb79672be55ca794727e4dc9792723e45c879071fe3dc778e71be35c678c717e2dc578a713e25c478870fe1dc378670be15c2784707e0dc1782703e05c07807,
    shiftX 79 pairs71 0x190b015c2b0550a814c290510a013c2704d09812c2504909011c2304508810c210410801,
    shiftX 79 pairs55 0x3155eab555aa954ea9551aa153ea754da9952ea5549a9151ea3545a8950ea1541a815,
    shiftX 79 pairs39 0x3195f2b655ca994f29651ca193f2764dc9992f25649c9191f23645c8990f21641c819,
    shiftX 79 pairs23 0x196b0d5dab3556a8d4da93516a0d3da734d698d2da5349690d1da3345688d0da1341680d,
    shiftX 79 pairs15 0x195b23636c4d85b035f6bcd75ae35b6b4d65ac3576acd55aa3536a4d45a834f69cd35a634b694d25a434768cd15a2343684d05a033f67ccf59e33b674ce59c33766ccd59a333664cc59832f65ccb59632b654ca59432764cc9592323644c859031f63cc758e31b634c658c31762cc558a313624c458830f61cc358630b614c258430760cc1582303604c05803,
    shiftX 79 pairs7 0x198b115e2b4558a914e294518a113e2744d89912e2544989111e2344588910e214418811,
    shiftX 79 pairs119 0x192b055cab1552a854ca91512a053ca714d29852ca514929051ca314528850ca11412805,
    shiftX 79 pairs103 0x194b095d2b2554a894d292514a093d2724d49892d2524949091d2324548890d212414809,
    shiftX 79 pairs87 0x31d5fab755ea9d4fa9751ea1d3fa774de99d2fa5749e91d1fa3745e89d0fa1741e81d] : List (Strip sumRep 79))
private def rows83 := ([
    shiftX 83 pairs83 0x197b2763ec5d87b075febdd77ae75beb5d67ac757eadd57aa753ea5d47a874fe9dd37a674be95d27a4747e8dd17a2743e85d07a073fe7dcf79e73be75ce79c737e6dcd79a733e65cc79872fe5dcb79672be55ca794727e4dc9792723e45c879071fe3dc778e71be35c678c717e2dc578a713e25c478870fe1dc378670be15c2784707e0dc1782703e05c07807,
    shiftX 83 pairs75 0x190b015c2b0550a814c290510a013c2704d09812c2504909011c2304508810c210410801,
    shiftX 83 pairs59 0x3155eab555aa954ea9551aa153ea754da9952ea5549a9151ea3545a8950ea1541a815,
    shiftX 83 pairs43 0x3195f2b655ca994f29651ca193f2764dc9992f25649c9191f23645c8990f21641c819,
    shiftX 83 pairs27 0x196b0d5dab3556a8d4da93516a0d3da734d698d2da5349690d1da3345688d0da1341680d,
    shiftX 83 pairs19 0x195b23636c4d85b035f6bcd75ae35b6b4d65ac3576acd55aa3536a4d45a834f69cd35a634b694d25a434768cd15a2343684d05a033f67ccf59e33b674ce59c33766ccd59a333664cc59832f65ccb59632b654ca59432764cc9592323644c859031f63cc758e31b634c658c31762cc558a313624c458830f61cc358630b614c258430760cc1582303604c05803,
    shiftX 83 pairs11 0x198b115e2b4558a914e294518a113e2744d89912e2544989111e2344588910e214418811,
    shiftX 83 pairs123 0x192b055cab1552a854ca91512a053ca714d29852ca514929051ca314528850ca11412805,
    shiftX 83 pairs107 0x194b095d2b2554a894d292514a093d2724d49892d2524949091d2324548890d212414809,
    shiftX 83 pairs91 0x31d5fab755ea9d4fa9751ea1d3fa774de99d2fa5749e91d1fa3745e89d0fa1741e81d] : List (Strip sumRep 83))
private def rows87 := ([
    shiftX 87 pairs87 0x197b2763ec5d87b075febdd77ae75beb5d67ac757eadd57aa753ea5d47a874fe9dd37a674be95d27a4747e8dd17a2743e85d07a073fe7dcf79e73be75ce79c737e6dcd79a733e65cc79872fe5dcb79672be55ca794727e4dc9792723e45c879071fe3dc778e71be35c678c717e2dc578a713e25c478870fe1dc378670be15c2784707e0dc1782703e05c07807,
    shiftX 87 pairs79 0x190b015c2b0550a814c290510a013c2704d09812c2504909011c2304508810c210410801,
    shiftX 87 pairs63 0x3155eab555aa954ea9551aa153ea754da9952ea5549a9151ea3545a8950ea1541a815,
    shiftX 87 pairs47 0x3195f2b655ca994f29651ca193f2764dc9992f25649c9191f23645c8990f21641c819,
    shiftX 87 pairs31 0x196b0d5dab3556a8d4da93516a0d3da734d698d2da5349690d1da3345688d0da1341680d,
    shiftX 87 pairs23 0x195b23636c4d85b035f6bcd75ae35b6b4d65ac3576acd55aa3536a4d45a834f69cd35a634b694d25a434768cd15a2343684d05a033f67ccf59e33b674ce59c33766ccd59a333664cc59832f65ccb59632b654ca59432764cc9592323644c859031f63cc758e31b634c658c31762cc558a313624c458830f61cc358630b614c258430760cc1582303604c05803,
    shiftX 87 pairs15 0x198b115e2b4558a914e294518a113e2744d89912e2544989111e2344588910e214418811,
    shiftX 87 pairs127 0x192b055cab1552a854ca91512a053ca714d29852ca514929051ca314528850ca11412805,
    shiftX 87 pairs111 0x194b095d2b2554a894d292514a093d2724d49892d2524949091d2324548890d212414809,
    shiftX 87 pairs95 0x31d5fab755ea9d4fa9751ea1d3fa774de99d2fa5749e91d1fa3745e89d0fa1741e81d] : List (Strip sumRep 87))
private def rows91 := ([
    shiftX 91 pairs91 0x197b2763ec5d87b075febdd77ae75beb5d67ac757eadd57aa753ea5d47a874fe9dd37a674be95d27a4747e8dd17a2743e85d07a073fe7dcf79e73be75ce79c737e6dcd79a733e65cc79872fe5dcb79672be55ca794727e4dc9792723e45c879071fe3dc778e71be35c678c717e2dc578a713e25c478870fe1dc378670be15c2784707e0dc1782703e05c07807,
    shiftX 91 pairs83 0x190b015c2b0550a814c290510a013c2704d09812c2504909011c2304508810c210410801,
    shiftX 91 pairs67 0x3155eab555aa954ea9551aa153ea754da9952ea5549a9151ea3545a8950ea1541a815,
    shiftX 91 pairs51 0x3195f2b655ca994f29651ca193f2764dc9992f25649c9191f23645c8990f21641c819,
    shiftX 91 pairs35 0x196b0d5dab3556a8d4da93516a0d3da734d698d2da5349690d1da3345688d0da1341680d,
    shiftX 91 pairs27 0x195b23636c4d85b035f6bcd75ae35b6b4d65ac3576acd55aa3536a4d45a834f69cd35a634b694d25a434768cd15a2343684d05a033f67ccf59e33b674ce59c33766ccd59a333664cc59832f65ccb59632b654ca59432764cc9592323644c859031f63cc758e31b634c658c31762cc558a313624c458830f61cc358630b614c258430760cc1582303604c05803,
    shiftX 91 pairs19 0x198b115e2b4558a914e294518a113e2744d89912e2544989111e2344588910e214418811,
    shiftX 91 pairs3 0x192b055cab1552a854ca91512a053ca714d29852ca514929051ca314528850ca11412805,
    shiftX 91 pairs115 0x194b095d2b2554a894d292514a093d2724d49892d2524949091d2324548890d212414809,
    shiftX 91 pairs99 0x31d5fab755ea9d4fa9751ea1d3fa774de99d2fa5749e91d1fa3745e89d0fa1741e81d] : List (Strip sumRep 91))
private def rows95 := ([
    shiftX 95 pairs95 0x197b2763ec5d87b075febdd77ae75beb5d67ac757eadd57aa753ea5d47a874fe9dd37a674be95d27a4747e8dd17a2743e85d07a073fe7dcf79e73be75ce79c737e6dcd79a733e65cc79872fe5dcb79672be55ca794727e4dc9792723e45c879071fe3dc778e71be35c678c717e2dc578a713e25c478870fe1dc378670be15c2784707e0dc1782703e05c07807,
    shiftX 95 pairs87 0x190b015c2b0550a814c290510a013c2704d09812c2504909011c2304508810c210410801,
    shiftX 95 pairs71 0x3155eab555aa954ea9551aa153ea754da9952ea5549a9151ea3545a8950ea1541a815,
    shiftX 95 pairs55 0x3195f2b655ca994f29651ca193f2764dc9992f25649c9191f23645c8990f21641c819,
    shiftX 95 pairs39 0x196b0d5dab3556a8d4da93516a0d3da734d698d2da5349690d1da3345688d0da1341680d,
    shiftX 95 pairs31 0x195b23636c4d85b035f6bcd75ae35b6b4d65ac3576acd55aa3536a4d45a834f69cd35a634b694d25a434768cd15a2343684d05a033f67ccf59e33b674ce59c33766ccd59a333664cc59832f65ccb59632b654ca59432764cc9592323644c859031f63cc758e31b634c658c31762cc558a313624c458830f61cc358630b614c258430760cc1582303604c05803,
    shiftX 95 pairs23 0x198b115e2b4558a914e294518a113e2744d89912e2544989111e2344588910e214418811,
    shiftX 95 pairs7 0x192b055cab1552a854ca91512a053ca714d29852ca514929051ca314528850ca11412805,
    shiftX 95 pairs119 0x194b095d2b2554a894d292514a093d2724d49892d2524949091d2324548890d212414809,
    shiftX 95 pairs103 0x31d5fab755ea9d4fa9751ea1d3fa774de99d2fa5749e91d1fa3745e89d0fa1741e81d] : List (Strip sumRep 95))
private def rows99 := ([
    shiftX 99 pairs99 0x197b2763ec5d87b075febdd77ae75beb5d67ac757eadd57aa753ea5d47a874fe9dd37a674be95d27a4747e8dd17a2743e85d07a073fe7dcf79e73be75ce79c737e6dcd79a733e65cc79872fe5dcb79672be55ca794727e4dc9792723e45c879071fe3dc778e71be35c678c717e2dc578a713e25c478870fe1dc378670be15c2784707e0dc1782703e05c07807,
    shiftX 99 pairs91 0x190b015c2b0550a814c290510a013c2704d09812c2504909011c2304508810c210410801,
    shiftX 99 pairs75 0x3155eab555aa954ea9551aa153ea754da9952ea5549a9151ea3545a8950ea1541a815,
    shiftX 99 pairs59 0x3195f2b655ca994f29651ca193f2764dc9992f25649c9191f23645c8990f21641c819,
    shiftX 99 pairs43 0x196b0d5dab3556a8d4da93516a0d3da734d698d2da5349690d1da3345688d0da1341680d,
    shiftX 99 pairs35 0x195b23636c4d85b035f6bcd75ae35b6b4d65ac3576acd55aa3536a4d45a834f69cd35a634b694d25a434768cd15a2343684d05a033f67ccf59e33b674ce59c33766ccd59a333664cc59832f65ccb59632b654ca59432764cc9592323644c859031f63cc758e31b634c658c31762cc558a313624c458830f61cc358630b614c258430760cc1582303604c05803,
    shiftX 99 pairs27 0x198b115e2b4558a914e294518a113e2744d89912e2544989111e2344588910e214418811,
    shiftX 99 pairs11 0x192b055cab1552a854ca91512a053ca714d29852ca514929051ca314528850ca11412805,
    shiftX 99 pairs123 0x194b095d2b2554a894d292514a093d2724d49892d2524949091d2324548890d212414809,
    shiftX 99 pairs107 0x31d5fab755ea9d4fa9751ea1d3fa774de99d2fa5749e91d1fa3745e89d0fa1741e81d] : List (Strip sumRep 99))
private def rows103 := ([
    shiftX 103 pairs103 0x197b2763ec5d87b075febdd77ae75beb5d67ac757eadd57aa753ea5d47a874fe9dd37a674be95d27a4747e8dd17a2743e85d07a073fe7dcf79e73be75ce79c737e6dcd79a733e65cc79872fe5dcb79672be55ca794727e4dc9792723e45c879071fe3dc778e71be35c678c717e2dc578a713e25c478870fe1dc378670be15c2784707e0dc1782703e05c07807,
    shiftX 103 pairs95 0x190b015c2b0550a814c290510a013c2704d09812c2504909011c2304508810c210410801,
    shiftX 103 pairs79 0x3155eab555aa954ea9551aa153ea754da9952ea5549a9151ea3545a8950ea1541a815,
    shiftX 103 pairs63 0x3195f2b655ca994f29651ca193f2764dc9992f25649c9191f23645c8990f21641c819,
    shiftX 103 pairs47 0x196b0d5dab3556a8d4da93516a0d3da734d698d2da5349690d1da3345688d0da1341680d,
    shiftX 103 pairs39 0x195b23636c4d85b035f6bcd75ae35b6b4d65ac3576acd55aa3536a4d45a834f69cd35a634b694d25a434768cd15a2343684d05a033f67ccf59e33b674ce59c33766ccd59a333664cc59832f65ccb59632b654ca59432764cc9592323644c859031f63cc758e31b634c658c31762cc558a313624c458830f61cc358630b614c258430760cc1582303604c05803,
    shiftX 103 pairs31 0x198b115e2b4558a914e294518a113e2744d89912e2544989111e2344588910e214418811,
    shiftX 103 pairs15 0x192b055cab1552a854ca91512a053ca714d29852ca514929051ca314528850ca11412805,
    shiftX 103 pairs127 0x194b095d2b2554a894d292514a093d2724d49892d2524949091d2324548890d212414809,
    shiftX 103 pairs111 0x31d5fab755ea9d4fa9751ea1d3fa774de99d2fa5749e91d1fa3745e89d0fa1741e81d] : List (Strip sumRep 103))
private def rows107 := ([
    shiftX 107 pairs107 0x197b2763ec5d87b075febdd77ae75beb5d67ac757eadd57aa753ea5d47a874fe9dd37a674be95d27a4747e8dd17a2743e85d07a073fe7dcf79e73be75ce79c737e6dcd79a733e65cc79872fe5dcb79672be55ca794727e4dc9792723e45c879071fe3dc778e71be35c678c717e2dc578a713e25c478870fe1dc378670be15c2784707e0dc1782703e05c07807,
    shiftX 107 pairs99 0x190b015c2b0550a814c290510a013c2704d09812c2504909011c2304508810c210410801,
    shiftX 107 pairs83 0x3155eab555aa954ea9551aa153ea754da9952ea5549a9151ea3545a8950ea1541a815,
    shiftX 107 pairs67 0x3195f2b655ca994f29651ca193f2764dc9992f25649c9191f23645c8990f21641c819,
    shiftX 107 pairs51 0x196b0d5dab3556a8d4da93516a0d3da734d698d2da5349690d1da3345688d0da1341680d,
    shiftX 107 pairs43 0x195b23636c4d85b035f6bcd75ae35b6b4d65ac3576acd55aa3536a4d45a834f69cd35a634b694d25a434768cd15a2343684d05a033f67ccf59e33b674ce59c33766ccd59a333664cc59832f65ccb59632b654ca59432764cc9592323644c859031f63cc758e31b634c658c31762cc558a313624c458830f61cc358630b614c258430760cc1582303604c05803,
    shiftX 107 pairs35 0x198b115e2b4558a914e294518a113e2744d89912e2544989111e2344588910e214418811,
    shiftX 107 pairs19 0x192b055cab1552a854ca91512a053ca714d29852ca514929051ca314528850ca11412805,
    shiftX 107 pairs3 0x194b095d2b2554a894d292514a093d2724d49892d2524949091d2324548890d212414809,
    shiftX 107 pairs115 0x31d5fab755ea9d4fa9751ea1d3fa774de99d2fa5749e91d1fa3745e89d0fa1741e81d] : List (Strip sumRep 107))
private def rows111 := ([
    shiftX 111 pairs111 0x197b2763ec5d87b075febdd77ae75beb5d67ac757eadd57aa753ea5d47a874fe9dd37a674be95d27a4747e8dd17a2743e85d07a073fe7dcf79e73be75ce79c737e6dcd79a733e65cc79872fe5dcb79672be55ca794727e4dc9792723e45c879071fe3dc778e71be35c678c717e2dc578a713e25c478870fe1dc378670be15c2784707e0dc1782703e05c07807,
    shiftX 111 pairs103 0x190b015c2b0550a814c290510a013c2704d09812c2504909011c2304508810c210410801,
    shiftX 111 pairs87 0x3155eab555aa954ea9551aa153ea754da9952ea5549a9151ea3545a8950ea1541a815,
    shiftX 111 pairs71 0x3195f2b655ca994f29651ca193f2764dc9992f25649c9191f23645c8990f21641c819,
    shiftX 111 pairs55 0x196b0d5dab3556a8d4da93516a0d3da734d698d2da5349690d1da3345688d0da1341680d,
    shiftX 111 pairs47 0x195b23636c4d85b035f6bcd75ae35b6b4d65ac3576acd55aa3536a4d45a834f69cd35a634b694d25a434768cd15a2343684d05a033f67ccf59e33b674ce59c33766ccd59a333664cc59832f65ccb59632b654ca59432764cc9592323644c859031f63cc758e31b634c658c31762cc558a313624c458830f61cc358630b614c258430760cc1582303604c05803,
    shiftX 111 pairs39 0x198b115e2b4558a914e294518a113e2744d89912e2544989111e2344588910e214418811,
    shiftX 111 pairs23 0x192b055cab1552a854ca91512a053ca714d29852ca514929051ca314528850ca11412805,
    shiftX 111 pairs7 0x194b095d2b2554a894d292514a093d2724d49892d2524949091d2324548890d212414809,
    shiftX 111 pairs119 0x31d5fab755ea9d4fa9751ea1d3fa774de99d2fa5749e91d1fa3745e89d0fa1741e81d] : List (Strip sumRep 111))
private def rows115 := ([
    shiftX 115 pairs115 0x197b2763ec5d87b075febdd77ae75beb5d67ac757eadd57aa753ea5d47a874fe9dd37a674be95d27a4747e8dd17a2743e85d07a073fe7dcf79e73be75ce79c737e6dcd79a733e65cc79872fe5dcb79672be55ca794727e4dc9792723e45c879071fe3dc778e71be35c678c717e2dc578a713e25c478870fe1dc378670be15c2784707e0dc1782703e05c07807,
    shiftX 115 pairs107 0x190b015c2b0550a814c290510a013c2704d09812c2504909011c2304508810c210410801,
    shiftX 115 pairs91 0x3155eab555aa954ea9551aa153ea754da9952ea5549a9151ea3545a8950ea1541a815,
    shiftX 115 pairs75 0x3195f2b655ca994f29651ca193f2764dc9992f25649c9191f23645c8990f21641c819,
    shiftX 115 pairs59 0x196b0d5dab3556a8d4da93516a0d3da734d698d2da5349690d1da3345688d0da1341680d,
    shiftX 115 pairs51 0x195b23636c4d85b035f6bcd75ae35b6b4d65ac3576acd55aa3536a4d45a834f69cd35a634b694d25a434768cd15a2343684d05a033f67ccf59e33b674ce59c33766ccd59a333664cc59832f65ccb59632b654ca59432764cc9592323644c859031f63cc758e31b634c658c31762cc558a313624c458830f61cc358630b614c258430760cc1582303604c05803,
    shiftX 115 pairs43 0x198b115e2b4558a914e294518a113e2744d89912e2544989111e2344588910e214418811,
    shiftX 115 pairs27 0x192b055cab1552a854ca91512a053ca714d29852ca514929051ca314528850ca11412805,
    shiftX 115 pairs11 0x194b095d2b2554a894d292514a093d2724d49892d2524949091d2324548890d212414809,
    shiftX 115 pairs123 0x31d5fab755ea9d4fa9751ea1d3fa774de99d2fa5749e91d1fa3745e89d0fa1741e81d] : List (Strip sumRep 115))
private def rows119 := ([
    shiftX 119 pairs119 0x197b2763ec5d87b075febdd77ae75beb5d67ac757eadd57aa753ea5d47a874fe9dd37a674be95d27a4747e8dd17a2743e85d07a073fe7dcf79e73be75ce79c737e6dcd79a733e65cc79872fe5dcb79672be55ca794727e4dc9792723e45c879071fe3dc778e71be35c678c717e2dc578a713e25c478870fe1dc378670be15c2784707e0dc1782703e05c07807,
    shiftX 119 pairs111 0x190b015c2b0550a814c290510a013c2704d09812c2504909011c2304508810c210410801,
    shiftX 119 pairs95 0x3155eab555aa954ea9551aa153ea754da9952ea5549a9151ea3545a8950ea1541a815,
    shiftX 119 pairs79 0x3195f2b655ca994f29651ca193f2764dc9992f25649c9191f23645c8990f21641c819,
    shiftX 119 pairs63 0x196b0d5dab3556a8d4da93516a0d3da734d698d2da5349690d1da3345688d0da1341680d,
    shiftX 119 pairs55 0x195b23636c4d85b035f6bcd75ae35b6b4d65ac3576acd55aa3536a4d45a834f69cd35a634b694d25a434768cd15a2343684d05a033f67ccf59e33b674ce59c33766ccd59a333664cc59832f65ccb59632b654ca59432764cc9592323644c859031f63cc758e31b634c658c31762cc558a313624c458830f61cc358630b614c258430760cc1582303604c05803,
    shiftX 119 pairs47 0x198b115e2b4558a914e294518a113e2744d89912e2544989111e2344588910e214418811,
    shiftX 119 pairs31 0x192b055cab1552a854ca91512a053ca714d29852ca514929051ca314528850ca11412805,
    shiftX 119 pairs15 0x194b095d2b2554a894d292514a093d2724d49892d2524949091d2324548890d212414809,
    shiftX 119 pairs127 0x31d5fab755ea9d4fa9751ea1d3fa774de99d2fa5749e91d1fa3745e89d0fa1741e81d] : List (Strip sumRep 119))
private def rows123 := ([
    shiftX 123 pairs123 0x197b2763ec5d87b075febdd77ae75beb5d67ac757eadd57aa753ea5d47a874fe9dd37a674be95d27a4747e8dd17a2743e85d07a073fe7dcf79e73be75ce79c737e6dcd79a733e65cc79872fe5dcb79672be55ca794727e4dc9792723e45c879071fe3dc778e71be35c678c717e2dc578a713e25c478870fe1dc378670be15c2784707e0dc1782703e05c07807,
    shiftX 123 pairs115 0x190b015c2b0550a814c290510a013c2704d09812c2504909011c2304508810c210410801,
    shiftX 123 pairs99 0x3155eab555aa954ea9551aa153ea754da9952ea5549a9151ea3545a8950ea1541a815,
    shiftX 123 pairs83 0x3195f2b655ca994f29651ca193f2764dc9992f25649c9191f23645c8990f21641c819,
    shiftX 123 pairs67 0x196b0d5dab3556a8d4da93516a0d3da734d698d2da5349690d1da3345688d0da1341680d,
    shiftX 123 pairs59 0x195b23636c4d85b035f6bcd75ae35b6b4d65ac3576acd55aa3536a4d45a834f69cd35a634b694d25a434768cd15a2343684d05a033f67ccf59e33b674ce59c33766ccd59a333664cc59832f65ccb59632b654ca59432764cc9592323644c859031f63cc758e31b634c658c31762cc558a313624c458830f61cc358630b614c258430760cc1582303604c05803,
    shiftX 123 pairs51 0x198b115e2b4558a914e294518a113e2744d89912e2544989111e2344588910e214418811,
    shiftX 123 pairs35 0x192b055cab1552a854ca91512a053ca714d29852ca514929051ca314528850ca11412805,
    shiftX 123 pairs19 0x194b095d2b2554a894d292514a093d2724d49892d2524949091d2324548890d212414809,
    shiftX 123 pairs3 0x31d5fab755ea9d4fa9751ea1d3fa774de99d2fa5749e91d1fa3745e89d0fa1741e81d] : List (Strip sumRep 123))
private def rows127 := ([
    shiftX 127 pairs127 0x197b2763ec5d87b075febdd77ae75beb5d67ac757eadd57aa753ea5d47a874fe9dd37a674be95d27a4747e8dd17a2743e85d07a073fe7dcf79e73be75ce79c737e6dcd79a733e65cc79872fe5dcb79672be55ca794727e4dc9792723e45c879071fe3dc778e71be35c678c717e2dc578a713e25c478870fe1dc378670be15c2784707e0dc1782703e05c07807,
    shiftX 127 pairs119 0x190b015c2b0550a814c290510a013c2704d09812c2504909011c2304508810c210410801,
    shiftX 127 pairs103 0x3155eab555aa954ea9551aa153ea754da9952ea5549a9151ea3545a8950ea1541a815,
    shiftX 127 pairs87 0x3195f2b655ca994f29651ca193f2764dc9992f25649c9191f23645c8990f21641c819,
    shiftX 127 pairs71 0x196b0d5dab3556a8d4da93516a0d3da734d698d2da5349690d1da3345688d0da1341680d,
    shiftX 127 pairs63 0x195b23636c4d85b035f6bcd75ae35b6b4d65ac3576acd55aa3536a4d45a834f69cd35a634b694d25a434768cd15a2343684d05a033f67ccf59e33b674ce59c33766ccd59a333664cc59832f65ccb59632b654ca59432764cc9592323644c859031f63cc758e31b634c658c31762cc558a313624c458830f61cc358630b614c258430760cc1582303604c05803,
    shiftX 127 pairs55 0x198b115e2b4558a914e294518a113e2744d89912e2544989111e2344588910e214418811,
    shiftX 127 pairs39 0x192b055cab1552a854ca91512a053ca714d29852ca514929051ca314528850ca11412805,
    shiftX 127 pairs23 0x194b095d2b2554a894d292514a093d2724d49892d2524949091d2324548890d212414809,
    shiftX 127 pairs7 0x31d5fab755ea9d4fa9751ea1d3fa774de99d2fa5749e91d1fa3745e89d0fa1741e81d] : List (Strip sumRep 127))
private def patch3 := 0x114cb933a08e476c7e02334057606410e046407d5f18b8074a94e1c20ca2bf8e811619abdc4bfda734212c6fbc4601097e62980e8bb264c05bde031a06bacf518030609d640962b9c0c80f8d6600a155ce887e04274a656843db8581c303523a90000efac1d0af36fa4e063c8aa08c29c5d49a404e2ebc03015f75eca023197715410f819b3a08ae68c8d00437a68e8160199ae80a796b48e00c6f70b203f701f0285403884bc0459ec02008349085e0be44f29400ca3b64cc05213158204c4e78070c084964405da27761022d95953c08a0488ac032d371380a2508a3bc06d879dd606ecbe42600a9766918084813bec0814ab5a83062ef4c401b51797481c41888a02fe51c0c6040ece1e8134462e25801b956bb011180c0c00222ec8bb015a720af040437a6d02e2d601cc0180d31f51413118b60060baf29c2e116115e04865eeb403f6426378a049e20bc09052bcee0542c29b608a258d3684d9b9138403d9d5826042ae182e021870a15021480f3b0260943cfa06bcb5c5a00917208481c889782c0d605047815fac601f140622e86806e31f8000e4cde384078e3dda503e92fc890101b6c0a41008129fa2660b642200e06d6a3005d38812c07f415560077a8405403f32565a0114a469300f986922e140e3969f03493a6e9817b1f282c25fc6556217687dc841bea25a2400c393aa980f10d418815b2ba4c301396c64f81d882c6080e482d36a07c0338cb02196449688e5b4e12802e56e4020298bb5de0b6c4a44381e793d2406368b353c155a752280910648c2849835906402a93c488079235cec02d15748f012d3073802a584ccae07a617c15015768e0281ac21144003951d49c0142d300f0396000af842433f3a009dcf9c1a0350bf5580a6a28121004023d9080615960560668365cc03b41281c8018b372ac04497f2d605d288d83008814544806f32e2400dd0de10001d8c98d3008d6604209cf00c2ec0ab55013e046a7c209025e3d6fa8044a0c8ec0b74d837215427f9bf0b7c11683805727a7d826596e29203a42365a02b42d8f400810769c00788da45403aca7d8c00de57ece8000b0737c09b5549600546a34301b423883f00e32eb00805c0774ae13f0b686d08ff30b2584c6add428204c874be0002c1c4f09af5b85f00578db974227980842148230e1e02b91b6ed8090abf57c0b5d159ba06c82689102be4767688e9a8c5b00c94cf1c006762693001b85a61f017c1f234c048553aee04d8a0ca2035d15e2e019699f070285d4f1d210f6965d502d0218d480b5a935d089594681e0642594f803492161b81a984c0d404e56d81603e0a3520019406b1b01022a41fc0a8d1d96806600f10f011d5887b013d1df6180bece983a06545745302261ed0080212d820c0c048ba7e04a29311301485389d011ba693a00cc40799604e4545bc009e1ef1a057c0555640be4462a60426016000af734a1f8016a58680027d6100e02f2a78c210df5487b007c2ae2d42ab0ea1dc05ac6dc5b02af3847f8089a9e3a84c7c1c880057a5b13702a103ecb80be29c1e00c045b9de55f255c32011b53656856009454c4b3c4ea740280a0ce6002a53a4181309735b009307a33e05ea1d80402843b82000f425009847987cb900098845940acd2025d811721b04402d14203e02087e18e00bc36adf00eda420c86a50cf07211c89e428014c2f6e1004b21e5c00134bb3ac05a234061027f3661a001723054805b91da0202643f5dd018e4a422816485e28846ed121e013309246c01604a45085330f65400005380ca054245cd7011f1acef012d9c224c0a989d0dc03988b046027727e8280db2330ac08d0592f004226b928192c4a80c04ec21d01400acc3b6a04e40a93b11034846c85500d92d0078904128139a8547418fb49e31008624a2142aa42493604fe5488902163ae0f800c9636bc0808af28604ec42cc3013f3bea28d4e0081740740ff08212280adc4
private def patch7 := 0x62857ac92462280c405fdad30f00e8d7531403f4f887901e9776c4004ebfd0340579f0a6807d47e9fe02a76b2f089e42da4f80e1d43c20085a321e909467e03d816ab9e0b80259a0cce04009dec2025977a6c81bfb2840c00f554d8e14ce642e502ec6ee9604debdd19800bd5d57803d8e49bc008168b2a0049284b38204d185d4075ebe802045e2488d00ff3986542d7d18488081c9d41b1438032d30111bb930407cd774d8067489a5b0ad74e936063708b148119472184064ccbd5813cd23513822d0fb4082489e69fe17a609a2b022c5f72605a9b350a000fc4d61e08c81408e03e54f07b820122348409e1bca5c182a771300a1b5a52d81f98857700bd9a517e036a90ab0013977a0c814cb740e411009202808046696603ae21109800abbc118061dd68361482e2086001033f7000d3b2a82409d012d8003f8c89f90bec4684280da39f2500c954cbb60044ed807092e75c3409dc28e0782afc5dd441040ec87c03a953c16015f22897c48c88858208065854503a933aec80cb279a0802adb435817a476d660add0034701b88948d4032dd20aa08321910f04212301b8077b527000e394d88c03f2df4590ba548698808c35a6840ba980a60082c104cc00b51bb6a810b36d0a42b717e26c17209e0a0035029910014931f4e806d062d8003dec41c808dc5c315813d2f86580db146166178a7c80103eb2dc160199ab7340097d969e6058abd4a100c82db53013eb0940c0e743b3400598bc40200b5694a1002f05ead40a9d8088a05baaf52d02ca2672180f30ada5409e4ecc7814e43566b0b305200200a3aaf840077cd34e40360d0838084712b540815a679200d0d368ee07903f0a0001f6829280c0b2d4a4a3e19aa7a01d6d448d0397202b28159ae11942f381d90e072e684f50b2f1d2f8011aa9973c0dc8f5a0a00fe066a1014f68814819914b75004c56a39a033ec84f500c65450300aeb3809c021d5ebd80464be0ee01b761c8e00a8b25354057cf54a200e0c5d40084d562f401732900580a653a2f21406bfc9c0ba90ae0d00b92418780709859420500b1c9003812ea3a01d10130a40e783e03c01b2c945d035c19ab5056828429800198e98a05c89d000016f5e296819d20503803e16b306068422d81037920a66815e2881a00e381d88c02ee7623400973db1d81bd11d16029755c8b002c6ae58110236164d0157a810502df0488ee051e4b5fb02fe45c2d81a81533c808a1620b603e088de0015f5be88042d8fd97806957114c03d29b19e018f5d2020097af704007f0b9c38021640654010311b2d803ca4d7c40cbc1a2c6065a6a8bb01ca544a6818b1ce2f423b57905416ca088270b1a3a2078469a4b78800e57613c066460c1401305ba4e0052aea11c013d56ad606884b837007f59294896ba1f020007cf0c2a067e4bc100202486c5047e2db2202610acc42068019cd0032a29e3b81362671780349651bc030eb080e016958a3e814708174409c520a0602cc751f801213430980f89f47040b808bae0053c8e46a009004920859e8ad1184be0122c2067425c0218d659e14847aac02900cc42a83a05428682a01375684b80282c600c01d14ca74038aa640c015355853059485411801455c178037a0f60d129542e38012e08273402f15c084136c6e1ce02184c83600f90df7b40424e8bbe05944cd3312b33527e04da28520c0acc76ace160a17cc4002a2eeff802d8228788b68b297600daa9888091953839012d8116d003442b42405e6258ba02d60428f817e09b03806d8fab0a05246f4d612d521a6f041da9914008751c10e15ce014c802a819aa3097905b0bc041542908025282d8802d32344380c4a5a2a404e03f3dc04344d99102ca0766b84ef9d757003a93793605903d46400223a6d5054b18e00040413b12415963546e00d3412bc8892a6625c26812707402d26a1a1027a14ca9807d2682780984e21440566424b90acd15e0890cea3b3380b08631220574164d012842ea5e81191844f00af02115a132e8d0be022e212b6887925e0880af80487201ac93cce012d2aadc81578ea0440ac83b93a01aa36dd80aa223c0a043723744c0ad43d8b00468738920a8d2a60201381324000124f42f201047d96b020b35a8f814809b3c808b4ea0d211c60f5d8007f49a5785068ff5c406dd0893a052445014006c018eb847907573c077c4532804be5e05100cd41c9200dd17b58809c426a12019e80d30
private def patch11 := 0x1230921a6093613c2c0306720358167b8c51c08702261e1112ff40c048806673019cb5253406d1f506201b6fc8db02d1744090600a9744002bdfb0e818d65a50301d57c000814d3ad2740ef17a1a8014afc80d13d115d2482418420840db581b0a08f62407100971458d060ca632400e218e8201848141d10a9b13f6f04e1bcb2f80dc8becd608de2c0850c6b1924f815333677010c4ff19408ac38d190b77620680061bc053030d00e31a108cbba8202877186f8041b8e7280e59719d2086666d1b03df5263d8073bbd4a01178028700516ccdcc0ac90955a80d6bb32500778485d400e4a46a5140620ecd81dda7349c29bd25cf0084c5fc9d042929068021f0631fc0965bd92205aed2c0f040c3c6140133974ab830a4b4882286c3801308dd74a76021c80b1440b599f9621796665ac1b2d2692f81871a39700e2d372d007847918a0bf3092cb845a39f370105c18a603390562c6034f5968f81a827c69009c47955407441060103d94401e80bb158b200d643647a053cad1fc101573818860e8312a40e689a3d011dedf534026b61ccc00ff933aac0ff457220280c4287602ee5cc9600d5b731dc0f54c4a50078e48d73030c5b47200aeacb89403adbd92607d656c3b03ad4381381c7a3c3340b657e800049493a350a68552f280c4a948d80c95303021246ca59b02835f69d85f800a0dc0188f551a07900f542039b3749c0568ad14684f847606607b216cf1038b186d780a1b5c24407e91549645d2acd2813e210a208517821a0809283acf427a81880200456848f8059b1a62003e9a884406864add3030714709802da4094c0e74db89a14b8bad19021d61c7001a596f6b00b1953a2807460291602f54f66e80ef9fc8d40b5d4d94e021e9ae1703982125504e63100dc0cdc11b761060b05cc092d6484c01b99ab02c01e9950e613c4c0c5702d13ded88509ada4680e40561b6161889d140b7b0ea9484f7af52642859760a8155a845aa03960360c80f511f938051c48ce000dea85d00263418eb8011b1c1640bbc61bb606ba00d54004240b1b81342316e001a8184ec11aa6065902a71550301bd8fc1e82da427238042cb1ce1017e5e85e006bb0c14c21458685625049e91902735385501b51200f8076c01c8e169c5f0a409865de2301531bb6d423b08e4ae06a05ec0e005c5f8600174a3324401d055cc406501bd74104643f078157a69000cd30b502033fc8e1bc0a200cb1485b10c323c2b651496205ee5c96b01c3536a9804f91b93004fc89c860066bc83303052b8a98102aa03e407c15a17c041612e230b0917ab980a4acc3640cf4699aa06360094900cd181228567a013700145710c605349346d030f3660604e09e577000b503be805f638d5701212871480c32bf0d408bc203fe05368acc3023b49695814a06471427309041201bca1d6708465983a80c709888009dc85b7e04789b426032b0062380b2aa53000c64359a203fc62dcf03250202b80d31a578008bd1da2e026aab4300b190dc4b808ea824cc24153c28a16024749208db2c503009728d3e005954c8901122ab83b0a854123e8499a9f17802bce83b20152a7ca900115247a017793b09c2144fcb82052a64127006236ef005549594a40921148b405067ac9b001e52e5180ba94779400754e05e047686ccb018e432b800642415a80ba43d982055e624c0101f432cc01359eb2ec0b449585205685649602be2564d81391ca11406dd2584e10f49c8aa02a42d81b00c52540202ac08e962056a4c8150a7c3501001391b4148003d39006018a968d0024b238ac8140181240098025abc012a8e92000d6372cf0d540863700a3cb1816051e3ccf300d54827c014795b05c24f91f18603d6830470802360ce80a69b25f4037d11a36212a615aa023b3067f812e1643880649148d21018585b80a07210b8812d98c1c80744e922a05462bc2c009149e28813f13f1b000152602a024e88cdb028f16052804e88f73429fc940aa034036d9e
private def patch15 := 0x8a55416b8159b517ac10cd3413200def69790393608b101daa8d75c0d708f542003ee460f047a04491052eba25a46631afc64090e1b451035f5a8f2890f38a71021c1f796205f8c31f403d15bc3b0181b7d0100b710e536089e728cc0b934471281941b4a4811b89114c061cdc45c031e6c25f81f32ab2402f8539ab608e208c00045f1968400133cc4d81194189e801bef29320461074860016bda32c10d05eb3408a66704604582567900c7bca31c0681dba7408a23e52d005d7b4378c593887740b702b57c06e08ea1900a8764b8019e32e38810a4cda4002deec513020856939021e1921840365e2956060c77a742c5001c6080a5bb53d40b39b387c048e122d5043f20a6e80a93577b00c68dc4d0037a4a6e103b854242051fb8f0d00feca93300452d957b13833a906006cb786d4288dc812406daba08b03fb25ccb01dda9116c1064d2132050a8ce7003f42e4b781cbaad1443088789d60680929ef007e10d7409aaa247c84c28894e417c26ad5f1232674cb00813a022c0d296921a02e8e5856099a6b2ca8da41c387806e52fd001040e29380b88245050092a34a7c0ec4803c004d2c51a7033d5d4350160a918100df0dc3d007547ad8404131f45a006ca65a1c30347797807bc7b864000e5632e008cb426e0296d91aca0290dc11802b354aee819b8d18dc24b1bf96001c2ce9bb08687141001ec9824780eb81c37e064c8edd002c26322b012b2f06b80c94a6c5636f09e462039b47c2701f902b3b006385d5620146dd87009d14e11e81861228b00ab18306c07ca2b46f01f467c5581d39e425c0cb49640c1548c046b014e6aa650199a981b04f701311c146ac984718fc646c100c7b4a0ec042594ada07801910f038b09cca01e30a835c24d4eb4e81024d38b902982a72005242ec4ec04397ab620352c513f030d1bb01807fa778a004108dd1c12dace05003be0981e01ca0bc4e88e08e488a17200454803b20be59002d1c09b40dfcda90a0488b115602c55500d80e9aee4d844a81950400d4cacaa0b36330bb00beb1c1386d8426af0073639003032b43a64858c9366b4039d0d46223d0bdc0d03910f04680c92d05a40178cf4b6059c9f86701a5582ba806cb180e40d5cd8918065423da1006f500f40d971cf41427297709801ccc289d02dd4ba338028b0a30406dd48b3e0384bb81808a0524e500980459900c191090a0506a20dd0b6229c0a01489ea6b409b0c83dc0484adc1c0a013c6fd84dda8265c0ac92b9be047a8b5ac09b02c51985b38562ec0db43c09205c68150d01d65549a8135a9112c8d787d81606a01e0fe01a65a06401a713e1b00ca44a2a6048a9f916035c0f643010bab100c07e95a12c04c87b1a3025251633807e1ca86009b9341b406983cc0401385888680cba1477401a4bd46604f0135ee02df3ba8200790f890028b06ec0e06260455301a64eeb800b323e704016d4f2d8060c5e10102663b4cb80102dd05825a142ad004e2285e1080d5ac4a80091b385c202d6916205c66a11101605349c81950b039c07e5429d606262b5210a314d665817e1852c80cb45e07c009cb284203142962f00531618682b305f2ec0344615ee02d737a04819083a02c0b2c98a8e05c02054c025848802849c1ab7b004c9538fe04648e0e602cc08eab01800b4304079c86bc204a4101bf001950a9180a0a6a4b406c13d04821a0769cc0b020c221817d0172b403993da2000ba9c13800f34fa82017d0c703423ec1941a04c4814ae08184e495809ca8508c072c0d3c202b4561de0a284522800a5a5148c0b90620e005ac364bd02c129a2e00d990b72023dd3b834217e5ddd201934b009803aa1a5cc040d33170151022148002c44ab1051681266c46bd230be01708dd400092118f9007223e48809d882a66058c0680302c30ac1900751367300229259e204ca6a05b023b3a2418478a580d809d80426600729707e021d3d01785518c02940300bf35c037288444007b45092002e227498204c57bb4021c9343d02651da8f85289643d809e49519a31de1a1d209f009ec8808a23e24806b0beae4232a8900b02a50540201520380c00454db2f000fe045cf
private def patch19 := 0x5dda7f7d80809df2f6039ee8dd10c7a2cc67824214c0f80311fe04c074018a7f03fa57c08844e861c8802bdf804e0646db03d00c47d43d81c295a9b805c9b7422025ef7cc4024277813019732660404f9f004a0352db20301467a87f090ca5cadc2c6ce35200610d1d5e09b47966285d81828e02689e905008de2587c02fd688b301e6ac715c0551ea134071cc1885040f44499020326517807b5b7b8e02ceef117008e3eb7314fd37c66c0f214d9fc0514a3266020e7503b01ac89e9c80df97814e04acce1d603c75460880f93815cc100d0f1d01150e4d98039d2df118169a7093010441234c15e0d501f0baa225110167b1e6680e68f0bf413ae66ad2002f77867821d8113205048d0a020570d48cc031364e3c818db0f4100269d715611ae7e2c403c3044f9821692f07c307c2d2463146e454400d66ccd980d8b3e74010a0870d20286e58ee0b9e5222681d60fc7b80929b6844015ae70b100b57267d81b3a6364405b09559a02a8df136019f095670455b9823408750fcf60236182d50b95036fc011e36004810289c8a81008e483a04121024905ea04c6540f18fd9ce058cc44f003a341e9c81a185b8c422b1c016e079a17d8703b5020d8809332f6dc0c346fc8e022adec3f02fa47af5811634a04428a18d2da06403b6320375122f80197abc15c4e69109ae07d40d4f301f167c810066b6f19c2431b583e03bcabe0a018e656ba05ca1cb4f40701693ba0672a302202f65824001ee05a18c29a17f218010834aa8029615b2c006f0dfa840e20fd91804cabcd07038c070c3004cb520ec08f98a088243ec7075006f50314099c2453dc0a956e00202bec892703942ce8405a617b62c0a30eac18046e52250091665a588188a5c274446906c88054c9bd6703921ba6201b715c44801cd8d9e203b2bf0a902e406afb084f3220900c44e12e80460b7c2602be51e1c8148a0f6f00b39331c2013a47e6b01c51c52a80022208a00bec05ba2028a1ba680b8113a3c80bf2fb228026c1e4de154093d50128853e2b113c1637fc01c970a8e10c6c24610a8220d008437b012340d6c991540278bb0c6117e1c12580482dc4cc2af52e82806a40ad0e00a624729001bafb00400897c0e4026a1325203143c60d04b22cc4440d682499205180e9f30263378e585b00211500bb0fb90001d805a4902042ad010043ad832023453d33a06004894c01dc5208d002aadb23c22503fc8a059486009018c5880285781e2120043009c80068c0107402b342e6c80e2aa23740c94759d606424c4c0027e302d400ed85f8642108e241805f4674a700ce5846581522192b00c0cc900a03700ba19097851c8a01820d044005e94e92e02da93177031606c5881581d23040ab4582fa05e65680008475228a005e29d37840bd4e9d4024ca7c6f022344690854e9dd1942a9c89aac03726b5b802f81984101568ef51c00ac1dc2205742293d088152c10049028a05428d91092e0500175800208006e6011622a1f42b706a11c00f8a045402e001e1205598bc430048cf831835ae0bc2001450c6f3842227229021693697c35565443602660dab40427a6e26c27d43eb5a03728ec3c1ac01941b002c26d0600155319560280205da11c3304c280d381771026491e0e0211c0bde7086d380cf01098956400870fa076145410d8302bd0381881298335840a3c9f130052c03cfc02ad1be0b80eaa1324c0a2c0aa20001086d3e0062080ec00752491940a9843018053c2d05402921c647014291b230043d2104403e46b51900c635cc4001e9e758c05ad1115624ac62c3502183a00300ff1e31442788f80e6018c90c0b
private def patch23 := 0x1b6028ea02e0dfe2203b607b3a02051f97400559e92dc07e6b1c80037e10b4780f9b8578c0f19373880374f744e02067a020023c0183700e6070cdc08f60207b03f35540e80e726dafc2b41c60c4088e0958c042a156e105368cfb940d302852817564be4700f876cbb85e42cc0f40d5c12d18229a3fb0604063fab505fd17c7340521185a003cab1a7a017d78a4a019700ba580c7da296e1112d8e04013e78a3182289061e00df57a14220168eeca037a4c4ee861c1534100579df8400204e2da5043433c0e801dbc41f40410865e807d6119e003d744cb101ceac10cc0d6181830137a54eda00671337a81c8aca008027560cf6070e96da003e036cc281fc210008b0d06b8620504d412303495ac9801dd19771c4eed3a0f400c4eac7409006ced580ca3546c02ffc67ac600f8e905612646be0f0039a25a9c699186360010ce685103b54b003811736824c0a6da286607b64158c004d6b4d2007d39403030089e9c413bc1cac002ec6202a01133454e80111c711e052c91e3803ae4328484b5b3f67c2b15433da04de4528f006771041811024a9640e592c8c6072c9683a01c30a55b02000173002d25588dc171c359da00ce6bea801fd9041540dc93021a007adf47101753fb4485421249e42c0d6f82e0670aacaa0b9347e0b89f88dc0b80541b50c8075a80860028310b3d81672e33d80c7d5c80a02aea263d03de2424881b30017ac0cfcfd35e120c4caa80bb238c5b008036101002cd1f4cc17c60c81b12f35628704af22b97c2d9cd632007b628c200a965e66881a5a4f4000e88df8ea004ad605b09193574201632b84700c954291a079a1845b01d06661101532e11ac09f4d0c6e00c8ced14019067002000d014a7806b5054960188d10ae0bb51c866015902a8f824d59f89a002ac2d8802d157211808a32c4342e9c03a18076c2cc780aa2532aa81d690e11822059f81203f418670022360c00059f23f13c0e749099e22f86b65f01d624134014b04f8e02e94101620020c810001e72e32881c397710008c1731662194c411f12e84f814012a84a90c08448949c06648608803960fa4a85ba9870340458404f0067e2e594039204451816f98a7240e2c4499a020aa41e00b712fa000591a1c228070969a8a06d05dcba11b04acf58029b162a825698600615c098c9b00de5f096858c22223c02758c01606c22f53503681588c00651c191806f56b240012abd922036b2086a80651769440b7d241583320999ce01e7494e501b903e2e024613fb9201a871238004660838018f9e524c0a213a1f206de08c600a0e5882c81961bc2902d30b40320372b607c02af49478817100a6f802216e24c15967117402b3372ca81928965800b94cfad006844dcbd034a1447881869924782af1191bc13ae0de3303093b43680e72715f408088043416964184c029a45691817486a6480a94db3040146366451266328e1802d2e308c06a94b26805c27f83e03382383809290127dc0be8cb9f6104eb5c9b12542d0e880072d42882c8c99156157a3919e01033250b00692536c408e92f9ee06424d4241a774825000cd2ac188089cb23a204f28a8d301db4a2a881771980b425a9540e206361c4a4031c10a1c00dca7a38401dccd3f800f8aa4c00a254a01b8586010180038425c30159259ce408e053444086329414801294c00004e67a09c010f5102d84e89a368423914500205c82b084025528aba056813118009f4452e401886b1ca028f1cca800fd9fa4cc0aec2ea38156a141230a9317ea6003c9c96ec0ac0a219414407ad13085b40cc7816884532400f941840044a6c54c01ed142dd8031a7a13c05391725e03d023dba027401ab00018a7504409c4aca2e15881c4a4018f44a86015115b0d00938ec8c8240e818aa02c013243048b85778c061d2487a052e5904a016344a87806c25a2504aa87791a021a7c968029a236558446a175140a18ab8dc04207909d00964ac2808e39f639c07fc62afe14ce1fd2302343544c009423913804e41b38004ea450bd
private def patch27 := 0x3302f55c012dbd223c2f854435607d69d9a40448372bc02430b23a83120a8b4a07d46a21d10b65ed53021328014430654518204a6ec942028277a1d821188d7e00cb45c570074aba558030470825019eb276440d59a80d802a62f71801ad42374000abf01300675b642a06dcc5d4c00326932a000939979410892a144079e30640023f77c11023a0223200094a76200122f8cad03bf43cf901063b93f80e358903a03e43d6fb01717809a00833dc0c03104f281607e862de002cf6f8648975b760380fe5410d606f291a141bd655c56010abb607810e4402fa00c267af8014578e6c843e0bec201104d906a028e46efc010339d7401be09098010d8c31da06c864e500c520ae5d82251282140049e314000ce4baf800567845785023028b410b477a820334626dc01c974e4e8487bbc0908c5d084944334b7259144507e1e0052ba249c05f56ccb0087621448021e696ce00e4b930142ea93820600927debd0342592a08593ac15ec04a985c3c0268e3cf20b942a6f985a425a6cc0bd18a08607280e9fb03b7440860157a788400170a65901300dfc480b2659a7f85a72be01c0e04e1376080c0ecca011b7040d00dc9c1a600ff87b93806f281d8d011c69abb01fa0953b0085d6f3c002c27da8e0b3442ee585ac1f96d40799a99b202acdc81a035a484b301d3a1a1e007019bab8025edb072010e6c67581f786c1ec0cf13726c276c728b000986c67304a0b6506c22687256603acd20a003b52ce948163ae92c00510c552804768aa3602633792881d800e5642d28273e017840c1210a7161c0d849aa3996406f585ad205dc9bd6f028c31f1c01e68401640ec472a00005ad308a12860c1298446b4922421f14dc2a152cb9433007d1d54c013c21e8040d09270b806b4445a701dd62e7205a823411425a98fa320310cbc7603614143f011a21485c68a5800a012d82c27f028059e4e003b33000827c56e27c10d2c5517033d060d38909aea32000017e2b2165e874a401704d0fd01b118c3d801d592860166a8289d12265c43500d2aff2e407e897c9007261745800bb63c00092b2ca158031581238029048e640b8817a1f8123ac22e809a54e20616647cc2b03752440b88f2ae323845c0bec8e10846c24a036122e7a800ca5080c0d44d0088069e2394801af5d83b81b38de380417d55b4c01e2b8d2d09360392f81629007640d644523016a25e4550ad40f6e98012b03104466172120068a530ea096c59e9081b50091480604e043a0284bb80b00aa5b4928496aae5bc04e0074a4002cb513401a85a05e0005aec30c06fd33b380202bb01923073d42e805caec24409d931204028ca4588026c30aeb055d8e170c0669678d010dc41649013007b2400edaa044c24b162a20038259a1608c95c42701a680c12429fd3086e06940fc580b4a0d614854b9e159c29cd30836030ead8c40b352001801012990a8217506bd60404a540209b252685819b8b61100b90de97c16162f524019a470ce040aabd34c0afc952ec021a859ce02fa3301380ba1048540ca02906a143c9c44f0af32da6201711ae1304b84d09440042ac8d502011e4f684a80018700c481b15005dc2c11d09611cb06014e9cf39003e5491d206121f08212c235a0081509634f4016cd03d60384964f909454fc7481040b574009091192035e037c1d01bd4c61c847fa8128c0a28e783005942e0ff0a1b45e0401730b7128474d0f23205ca0883b0ad410663815c81e4600848fc2280368351d202c80126c00d102775801313519e04d871c0a01e845c138055a74078059852bac04bc7181c02c112a30015e80c264016ca839a154a290da28a5288e581510853702aec0085e03f87e8ad014547668850e9be3e40309259a012309442101584861301598460f02ac03c81e04cc60c84118b246d3015782c0480a48870f612528b8dc10d644e8380822214180878492de049a50d09009249803013715620420b92601615400ec4800034726800f81ed0a00a3839976352434035
private def patch31 := 0x4bd9550e08ca5296103d60232d0056bba7302ed1851de02aefa4fb01e714b8880213f705c248db9c52013efbcd8045907ac600f20ffc30268df10ee1632dd889045c074b80480b7787021b9e3b0a042cf342302ed7080682310db49cb018c03ba14b6d0a020253710c081ea1148a010ecc22a42202f708001ec3c56e05b1b0058410d8ff1321612c59b4004e70af6842bbdb22422bdc1bd412d08cecc08886eef781c5aa963c0d613540205c86369a108e6a30c82199b828c07215251202c2e895803cf286fc048a290a8009b5c40d8036ae514b085776c86019c3240d00fad1c1de187c4807a020c32f63000cbbd12c0bc991a840704b4c9204133b43a021c9180340f4115a9008261117304233280500ad3a13b81009000c6185a318fb00ae28371844fb437e42d2d3fb8206dcb683104232b80b053331b6ec0cfd63ab006d4899d90387346fc01fd8da5d00fd0e91ce02a4e701a00a94b34c820c1571400e4899bf8184a090360c1122c6a002d3705ec0facf483e06840fe47187d63d018009b755640a48b650007a2810710a276c40f80343466ac06bdba03a0062dd9180bfd16c6a84db0e6abc2af5762840174abe4110c72a35a003737a0140de53300003d05be92027159ad3819c26654c0e3d1710c02803c6ae002e4893801d69c63c84091b702e06a08258e0b56154fb00baa089bc0e90ec18417aa4887a01ff6703980133601c02df0ac32a018cd7824012d0535285e008447820d5a0a6000f8d111e08866ae4781e58d42e40ba55c992028a8ea5202865d081019ba6d21425e54fbf815681523d039a28c788133a7b6e000590eca4072c3c51d02285a8a785879b06cc0a856096a06881b5ba014c6522d0160aaa0244e2413262062e2d1d502d15126484191ed94402ed940aa13fe0925c00c764c24017a9d965403299093c00d8c98160aa35561c812126b6b00e445695606c070830010a6383905c980629009756216a00725366c013259cc400773132b8054570aaa0254b9951037c0647484642fc47400416caf8029e24a6800c346f0c01bc8e12f440a5821f813baa4d8f02965280101a5998270046d810ec0008bf4e8027c11908818c2060080c6101050046495995001058aba01a193843c02b15fae8108ac001f09955be5985a108c4b004bc26ca805961a1cd011957cab00ae29e5e80d84388ba061c728870aca1e0d70162a321180c20eb0622534904e0020b3d2e780892d82980839272ea169c22c3a03221589800b52cd1c028812f290022cb5c50021a3ecd981452174d00d180f01226225acda0a504ae7e80ecaa41b40c046928c05dc7043f01e852c08816693a58c05015b11e0614558031aa5336a700b92a915826ad1c2fc35e84110c20b4570230013aba0a406188f408031e5e5ec12ce37022801eaae2702644c8bc015a664ca900cf55429810ea5a088272d359b211421be1c00a651683048da9030846412b254018aa509f01a74b07e006fa85384a754b0388056a5e8db09d748e78857c0600fc03642cc12034c9b41c011d06700002829004806c53086a04585bd74094a4ae730407a4f4c408f4fe11c0446824a3021f36aa2013e9b514c04fd34866029e9981a019a4a02e01688a803c0b286d8aa237639dc200614f000890e20d1a82a4cba14c030e7b565027c024aa002e9917104b246300a04be7384409b61a6e100711e961842192f19c018e9a42b02713521c80cb0197280810ab2ec050848cfe029b09084815681532c08d8042f801a66e19b028a2d01800fd92a60c0a24b486203c286035028316a8c80d6a2f08007750888814d62c132016947a1380cc8766e0033c37bb0021483d3400294ac3d0c99905700223461ba605322c8b0028a2621c006799a6540a90148c004982194601e23e44b81089d803408bcca9b2018c894fb00fe4546b80be1e54880870752b0109c92006
private def patch35 := 0x7eeb5cbd02ca6d0e3824909e0700ea96e31c00cee022d0c533aa9981f92bf3e00a6c8fdda0674d395301c371ef682441010c804fcffdfa07ec0be2b01745cd4d018f3633b403ada1caa011efb00109db25b810204a7f2fc4479d7b4e08f41d44b0c682a83d00e2b309100d498babc111af74b9039f5ea6009b8b230d831848c858077cb4032044037c5a8055b478d01144ad95e0114f28fa040a4a024061586c6580b29b898a01c6e719f02c96b89c8074242b34108d00930087e4dd1d0396377118136b9218c10f845a8a06f8be863031f67c240e1f9133c006851ad70050689e8d04213c62b821b98a16009b8d8564063ec4d450a8353d288190af262c001da840e0712b30eb03d936cda008491ebc00a49a02fc12ea592e0016276239814c2fd7a00238045ec17ac77191037241afe85cfab12642075cea88037ee80240aa15171f013c1a1a880fcc3eb6008781e80300a46baeb01a72d35042fe43c33e0606cac9403803c0fb02171071900f291a24001e0e690002f63ab2c00501acb280d84e1c0e200caa27003b02fce081992f10700e8d398aa08221c8f303353d90381d7a4a1f830345296824944f6991c092220602080ac0500145c29b007fc2dcf4005a71041807792eb08604dc2014036cafa2012fc576a881f018e12c0431bc048170e9682202473573a89113046682c656593c118498a6202985caac01d790b5d402047fd58064aa880a0271526e985ec8d42604ef8c9826217cbcddb03dc0103600b7057a840deca5b2813faa0e08039807cbd8022a62924037d41464078e3a8ae00d36a62a8158a0c7ec004994ace074a0415403a335632816ca027840ea4bf95e06b42c9c602803e50a80f2a3a8a00afce83f602366027d00946823e0100b140780ee80509426a06217d01ba60e9301c885a4b806958f10010aacb8d900e0612ad00eeb1204c016d6fb5a2006b71b103a51c22000472f65fc0e88640ea03288e21e01fa08332002294d9e00e942206c069c8005900321d53f8555a2f68001ad8e1c6161e599b009186128b80d630b00805690c454160495c150b472aaa6011c1898802e048491e034003a6302cf338e1818d8176d0055d49b8a170604cc00ad3390cf819c10e5a4071d770c406ee270cb12350171a001630139806b91b3de16108902b037b1241488102dd55404ed39ba8065c6850e00ff60429811babc1880aa0f2b3412f2ba88f0b6d0bc17800aa557a00ae8e8b08130052a3903431a08b812713d8000d5035198068044cd4024451e54003f2c7474296d2c23205c0709230ae5102c780262aa56409793786a010cab538022f4fe1e80ee84485808d13b12425cc1b970006349eda00bd01589c0be898a32150e68d80087b5903780a72b71a80079083b613486d5e0098454e0e846b2bc07406d80bc1e108eb000001f95001f804422b6f00c84400d80366a544001f04c48180a920b6e04a38c2ad00116adc0d031b0760a006c81788c27f9380dc14f876d2c0b0c1c24004f227b03426d13d1ac1062aa4b209e93f0bf80152a91a40a78b0294059a48919026f3d880854c9145a80b18ba1bc030a9b0ff0952360e9806f2006d407613589821fa811ae0a252fcce0008a9c264010c95c0a057245d2b028211ac480652980680be80501405d22c0bd025638c99852102e6c00b8c8781a05cc3c02a002d5240d848f1cc6d4075d29002024e9ccc502b300499006e2841680a98a81ea202c98d19028e2849100a52682bc482408b7401a09fc04006e4c48581261b447c45d13012404ec71c63220e4345501690cf1600a901d25a12c0595c3018449664014f0e3468025921a6e13f889c3f12c20246b0462a711b0045d012d6059a1701a015146689854299503405591d9ee01b281d6b028e26e74814685c4b402453582e037e8c82d08683a8ca80f69ee3e000852e950145a7748400a24a26580469e85e00121251c004dc4610e02891607e85090db5e40a885c8f8026a8e0b0094a2bed100fe1f40080aa8288340414774970aa313226850784a5e406550f83805323300f
private def patch39 := 0x30157d2e00c13f429827d1f20f201047870e04633b06a8154ba54500c7956c86079cbb0b602226defc80d50fbc4c28a9e68ea04acbe26200357e8168581069b240a092f55002cedd21701d27a07900f4076c1c0029f0204019ade60f0c5935626823196800c065db540808c60610d0c015040784b6bb8560012c1a62405a2d358103965e24f821d01d5e0112883a3e085c36184029d710420e2e8bf1d02725d79f4075aa117b013655d4c80503358f009a955cbe0290e9d5803b7492d2021d98a0b40b51a129605fc55290044e1823501f19067880da03e4c00770a0d28010944b6285e1a704a411147a83207f2011c203721d5270564849aa00a95b118013bae48fa00de7507981c297586402add6958069eae56909b67166d0021ba90040529c7a1e0164e98390ab05470385813190441008d78e2043ad653f02fe0013b01cf1d36c02fc882ab6057eba19b01c76e87780aa23da4005f9bf1d207ce3297503eb0fab98d692049040afd80aba17f6608750bc843c1d020a04e04829dd98a0c068e9d177038321cf7002f0aeb2c04f828d8a08043b82003b11c2d61a008b02580ec1099640402d541401756d25581cd05770806559e2cc02049fe5103ea1c62181570af98005ddad09e32aed5478024f558e305d29bf30408f08e4e807746402d12fc510a381bfa1d10c0d6c3cbb2065434dff00b652714013830614827c99780c06883b9df028c5a2980176a3e6780671911f2047ec100901a75deb801400b991000e8a1d040256c98d203a9002478177a295c4041180ab416e060ceb037927c7e01592605840ab53c27e0568a8096026b3d0fb88d5a9a7040dd84e26804f43da29034b1cabe01c411a154253cf3c7803ecb9cce038a1c40d018e9b45740d546aab220e2246760abd244f980919ff8c0259431cd200da9360d0aa53a6e2017e9c95b02de03e9a034965e212102960c6f81b20924740c4d0e8be151ca4496010e5ca9581bb87425c0c80932ee0686604ed00db5c0a001370be8540cb007afc04f4a30d0032e1bab1015901b7b40b287fb9e02c0bc0180070600100cbaad146022417d8d806546a8c60b103dc4401222814a02ca4e105e0384a5d6111965907d81192a61e40cf0b600603ccae48b021854c408121a95070016d740fe016c1064c02453fccf09790ef5dc0b20f6a281472a246808f15ac4784e6a844f809353f0980388825ca015e351060027ada1c802996c00404488ad7600715a44c015921f1d4091925244131cadc7b020552a14818700a4e405156282205200f1c802b93829980a7a745bc0b70ef06404ca8e0ef10ef400ed05888913e0026952a1c009eaf497016f54c1004382bb09c24d55197205b24e91d02ad3ca44813a9a258000692132a0350a2044086a55440018587420c27f93304601e4a34f009595164680fa25926803353ea2a01908d98701864aa9480ac1567ac00c015428142e059cd00a552845051d8a56b808211d0d224564799e01ae400b30033a7d2fc06a91da06008077db000154e86d010122d218022541040059a31cb802dd06c10002d2703442b188786202ca9709602453e81e806fa6133407c114828006457dd40a851ec9600072692d0041cfa2f600d29ac68016d4149e015f8581d40968dc0e02202918e301e32cabe00b824609c0910e788800428e11c024311ab6015d85a04c0a585f9d0008a2a9df013949a0481550b62540ac8318ba0296439bc006f4b40381530d60400aac5504804845c909096c4720f84e41f7390085ced0e4018a910ab02a30b44184d68366b020a4fa2ac04be5e4690a1e2ac9a054809c284401520144007c5b1a6
private def patch43 := 0x7b2a6da90a90748b180bd9a7c4c11f4c01a8024cfec8d04812367889063c355c320410a34073ac9ca500057d88882438472dc01e997cf007a0a8981147f1dc558086010c800adc015c806b02a2a003ac1973401e6abf4d401f9b7c4e10c4e5deb023076e77023196f22c0515ef89a03e6f281604213e0ad8070b129d426adb041c18e21a4a101714656c81ad016a400a85c998207345665203df460d680c23ad5f0004dd137405b8ce9a400926632a06249a13500b65be0e41598ca9c803df41edb817f368038072c845f008945b4e909147a43d807e95bbf41174700420460ca20a04571de0b86149a1454103cfba2e07e889d30041e100c900f8263a700f1d33a8e0446e7c0303566240280fbba60b808b1cd03201bcd6df3035b60e3180ef36f64808689f59e088e1801c043e03e65821f0c714c034dd7996078c79d9d01596c4df81b1a347b8308863a5e56fe8e9c302316cea2005825ea8c028dd783600e6ebc0303ef298c381b72d32700da5699880050e256801de6ea9f021391f13c0789c5112016ee947808640d57301eca301dc0f94f99ea04aada4480af66128c81448d7a840921a8a54006e17edf034c5708e0069acf92c2a91a006e053cd041610166c0c988b6967af806adbf8960790854b2031f24f2385e18556c4904019876016eade4c0b9c27ee201f20d452c0675b61b207e6414f80ada594be01c125e3a40a6cbfcd6033ecfd77032b52ea985b124f56c0c7d6795e07e44e004084365cde81e19934b0255db800c15f2add50026e658200106979a20051055568161eb28020aca5ee3d01c385d7202f945099407a85d82102f15b21c01e78b247c0f50a612006e671d8303bb32e6d85cda052100a74f645406f2269c60a985fa63883bb116e82c69558b20538bd8cf03a93467481cd1ee1f40e801c30001f4bd5ca007b4912c00ebb2938026b99e032073e6f03a01cf3c52d0417b3f3e0005c6653605c4ac49103bd1845381c18cc5dc009d8c2e027601850100f752f0781d49133a42c1d468b4176e3e00f098f1734181c899f0a40c10ac3c8172c5f02c095c4a712057a0d180004b571b3a05242de360b9328a5c81219599000a013a31c13e8bd8f6032a2e2cf8dd002430c0d84b827e00e6cbc5b005a6506281d20461bc0e740014a303ca25fc00c764e33813b95f87c074ce646e053c9dd52015762e0780e03020844dd077a1a00d2c6c04037f1fe4781bc10c2e40495860ea07080507b02be4ee1580dc248788000d8612401b6a89b50246207128038134978044d7f0e404c8a8868006206332049829168c2b50c1334058e37dcc00885ae9a014ea344d802b15dad005a45699f02255564a04e32ce1c8048954ae8309ab592508fc26722004724b78804697480e229e3ba43035120632011591f8300a793004413b487dca02aa49c3288b22ae5000d0c3b9e625628b8d1024d380de81a503b1a001b94132a13bc34a1c02fe3982000e5ab50600c8ca6186114256a2f005111f220500a9a2480ce07b82c13c4a7c8308b14fcc2015e0856900bec402ae00a09dd8e00101071e019c85c00801fd6782e22d28a1b808da58e2881302541e00291630f6154685491004758442018e0c016047e125a5c01a01222800383e0ef015f1df00c0c680e8e8145851dc502bc154b984cd8a582429c42bb6c0124ab08601de108fa01511e91d0015d34ac0034e8957802a63c60e8045aa720c022d5387605f61bccb01f14ac6700a91417d064f10633a05c8318ef02893d63c8027a2765c251d441320134a5c9e08a85304200cb2464c4022d4b91601eaa3892021445e68047628e1c823acd4ba405aa270f319984ce4904810467ec04c53b07c01f2125f802e00040484a0a6829c0910fe0dc244885c41023a2cab4813794c4fc01f8ffb1e024a9310d02d513825803914d77c01f0e236411069650c02ae2a62e0007268360094cb826a01e289d4902a00f48c015992702c06552481002481d1e200314b6708072a6601004910ca6804dc4d50e0ab518c0001508ba35826bcb531e01227698600334c41e8428a3d42c0701110ca111896870029013c7b807b1666d00a985013205503401e02a41ce1000afa322cc06486d36402949041702ae02e1e014d80032c2a904d90e13d07e88c00df44e8384002510702908d58be04bc5ec8302a310e0600591696a802d0f92a023fc6c8f9
private def patch47 := 0x3324934005a8b4756c12388d0ca0096b36c402a751b4c81a73691fc2a1de10ae04b4f309a03b028f3501693a12c010fd2093e27a2bd01404045603b05e2ac55a00129f91720364e51de1449038d8006715cc582195e232c06aa176a309547d20380d3bdf2200491f118252546db000458232a302081037a82fecfdb68113cf9c2d1a8d706af063a0ac2380831dc214089058140002678aae01b031a4900d5d8d25225aea2a5904274420982310d02b40c05b284e18a85a40f03f7030fb822f8a92f00fe83e3e002a65eaf503ab0b923007631e95429e18641e101ae997f040e3d09680debad36c11406d0e808825a05c0b901032400a72bea0c02f93756207da7358c01b673098819b96d9a40f9d300b0088c3b46c03725e60985eba0b5d00e2569120083215177013375a6c81613166740905c28b6007ea868c03ee03edf016c3394180a697fb9a13d2d01c701a671a86084132e8402b4da183a08425449103bb2d0e880deb8d31c0901a1300142c1dac503e73749e842c8acb88031db0b56058acf42302534433b8568896a2410944908015b829e8009ab12d65820f8261a80681c307a05b2c5ce003321272601f61cc09005256248a06585ce3602df6363401fc8115100bf16f29207be794050391462a882090861dc0cf96595007d86b803080d7087201762fd3800facaea022044d9964011c6f07d01be9b471c0facd087e04b6d2c2803d63aa09014e30e4bc04455bc802002e003801422cd57809b32f69808f47a524048acc8f001e96aa06043b9c2a7c2f9c858fa1454ce05102e35c23f80acb3855005d5a4a022468cc01e09224db24845d3533980d28e3b4804b6c28d702de5944d812caf84740eacc51961772494d8029e33f170063868a840c3d4d072070a1b98c0172640a101622ae4a82bad598fa070c7b42c02436144b80ad337368215977b7601c2d101a03733fa088114939974062198094046c81e200ba01868a81da8591e4052819d120236c850f00b745122050805f9900499970980358c15020ba610828818f1f156c0d64f211206ec6746200e53dd26042932235028797594a173e1bc2511985ec9181bd0f7450057d859d01450b60e01b861a46e018aa4014063c18e1180720350490af44c21e05ab04f5ac256588002149c4c22b037f1307580d89769200e1c05176230041a5f0b801b85984370e39c4025924c1a05da94800025c5701405a11b72b80de86e8a01072c2ca302974e885000230d1e00dfc4081e03c0b902301f35828d85b013832007c9659ce1128c242f033a30c828d2b8fe864245c314c406326653d0141594a88858954944053049cac06765c8e81067546d000322fd1e009385bc3004a88b9950b5125e5981af8b42e423e565a8603aa875db03153c21a00612f5020216452cb000e6ba0e108ea5dc2f81442741ac05d56e83616ae18c8d01773af04018c16a4502d285418e01266322e032c092950d3c26d164001d6a9da06146e07e10fc33f0f014925304829cd3382a0246b402003371aa468161a1206002b9690dc05ac5855901c64daa9016e9a841c0c9c2c9b8003474a01003b59c13001fabb3a00ca4610300206861cb029a44010801aac404400fd0d3920588708d402ef3024b800c1e27a00c4c808c604fc5bd88023d4a054006aab32400bf8aa05012e6a011408dd54470895a1b8384052d4e84215905091a02494009000262a226c085d0c25e01bc779cc0ae00b68a80919837a0042513320056454d1f02d714289803929b0fc2a8c082ce15ac0750e1a6e2b6b2814a8985b402b8b6bda004e829a3014a436bc817803d1180a34da176010ca04b401c44687c0097a0a5ec02bc66bf201bc9f41901d80f4e58508a1d238241ca8bb005a40c8ab0034164fb80ad2582f807fd0c17e00f8009f702c51705884419527640a00d1850010a9c455010a232ec04bb24a1d8098cc91b0055a4603502bd008488c410ca7882a98131d604546c50810d949a6a010b9a14ac26fd1013213345559b022f3aa368039a552740ac8318be15344547201ab20ad285498e530022b116a160094914d008bb49e1d04408d773c05ad1017002ea8a80a11b50e0d1052817f284094c4426a006e7556d
private def patch51 := 0x12349197e078cc3c770a1e1bb8780123349f40935e5986186a7e17703cc5c4940141a1bb240b51c1a9001ecfc0c9017d0e58d8205a9f1900505a14aa03b8f641603b55ee578058b5c8e8059179d14021eb5ea104751ee1f85be2708244e690345008465c1ac0afd0535f8cfcbbf360030df08100486ec851026a74a2d8518bad2e421d5ccb7e0656af9f812b430f5b8067ae2a1c0879cda4807282d654045412664020aa1727c2505694fc01eeebd410a3515d6e81fd1506b82e044c49604d6e08220c0c40e17821e08f3c04af9af83806b81765e020c70c81812828298c30e87305802ea13ee710d67408c80b2b9743009595347e0264ba24900426f2c7810a3830202ec540896171aaa48308b3694ee820482e56021755d4d413acdf4b1092745d4d845584ab680b5993018152cd044f03f916e9e01a312d8b80c1cdf470046ed1d24004072214014b3145380c797385201768be91040c01e4001f69820e42cb556a4a01e4d2d880bd124aaa01962bc3a010002010835a0935fe020a52b1384e02389a4284193ac001d4d951b00db6de7201fb8422080cdd578c2070a93c4b095e68ca8009a32c66049bc1cd04073084cae03e818e3604613603940ea48b2e8066ca58b403af3c4190087177a7404f5ab16c21dcd7c2b0b5d2dcda00bc2e471823453647c057cb5c3103851bec181e30bf05c09c97d07a073a14d530bbf1223a0497b1950400587b52206da0d99401ef6282b01898307bc0c1015bf0054e49e21026b4c6dc856a2a01442b78ec38a03bcc3098007f167448d359918904bb54012c0370c506800556601685749d76b806e0c749a072e1b8a000555deb785bb97d1b00e643b87805fa96c4c00704a30c04c22c362409715e1bc06c86940403403e424815c8de800247d7c24807182182b02984fa8c00de2f424c0529848ea06c64490d01c45e81a01bf0ff1040ad10faf40218ba93508154f2f181bf0301ac0d10d314a02bcaf17203712041a016923742009e54d838245c0d22e031a076c801839665d001c958b2606bc098fd01fc580680078afa03805a4d34580396b44a8015d486f1802bae245c0d0852a5205b2189c10302174c8804d2c055803197781e04d04fdec01f05761a003fa477840a9c35bb201aaad55802d14404d8527a4d53c07096106c024cb4ccf00495c05d80df1e27ac0b610800c02641c63f01e855a1d016ca070f005cd39308033a829d0031b0a49280162377480bb0c024005887d8d20a7f47268817c18d3602aa428b5e041a82d8c00752511405688ee58424c14426e04a47757102104dc51015a81c6282ab8e89e21222a610702da32a6104332ae3142ba4b795c04888ecb813032381e8051ab008c02155805a00f09797202ef1a47d011824329801c46d43031a48a1a0016f51c08016814c3b40b143729005104597600092a30001579913a0009ca83f8008ca744e02fd0e81704d12741342bcc4e8d8350c734c10a86298a585750de1400a109b2a604388d03700193b4df04e8a0d524088d0f96205d818424005b4d68481431a929800213f0de00b49f417192229ce901231ef0dc06c50824a010c4c9df088e4b47800e0a3c00401493985c02d08f0ed02c516c1a003fa6f0042b101211c00ea94cec0abc19423011f13655c03f4f5aee01f230ddc012f40aa8004e9b0694619d2e9380518444e402a31c857053802d4f02490bbb52026a900ac006d306d784631856a80960cd07015482cc310aaa08806881498769820ec6bba012bc525a1003d3e6ad8061a4321024491b144139c7f84d
private def patch55 := 0x261f42cc09243ec09142e4a88681fd2c61ac0d05b704c0910034b60b580b754823919018825f5f580a014ef516f038b3d32a81f489a8d030ed1989e143ec0e6300a27d65284852b1adc6a70cdd9a06b8cf8a700b61778c063b8c01ac0385ed9f00456ef02e03f153c2e092a065bb409bdcb21418501b1b1038932924802dbc84ac0c91a90080422e2982018e58148009f171be40f4d3ca9a0256ec96014650c80880bdbc81cc295cd6d9008bc13086012a42d6a80b1bb540c05d0155f006f6b05640b785e4588184a6c8b80b69aa83c1316d71ca00ae6f2d8821689148c07a5a7b70078a9d0910be11eee084d63765880af82ad3e07c402dba09bf7261d85a0aed300260928d22063cc1497039143cce048caa29bc25c547ce20518d30c203c1492518a0e0213140d6d5c9da0016dd95a03ce0b8d701dd0b371c0f091904a05662568702bd4c90981f21cc1d4052d5b49017fc3acf703f726c64057fac55600e5d2c0f213ced60f602d44530c08798bab100541bb05402b4c9db20bd2090b1013f32139001cdba826007e5aaad0398090db0877b5c4400de51c9e61372d3cb90206626b401720049202ddc1a39c076c3a94f03d42621d01e911f2840c4d5517404347c65603cd1627784f7b1354c094c1c4ea022c76a7d0aa35e60f84b5a529080a60c9c70018e3d69f0802610d58185a2a6502f2447912077a3c48c0a2b6261f8051b0a62804bda084805a298986006f5031204f5af256c418da205e1758394cd01d562c6005d591b10c0bc113316471830d3f02c01c11100bd32b0dc05299806212c427a81021e5f45781cd93e1180e2ca401e03aaac98e02215d416008a06a9e0031d533a02148c3904030e43a8600e2afc1d80995412cc1234bf913025f5745901c680c0380d40bb21206f6328c9325f4deba007730f1582df06c91622d053e5202d14ba56812525665422c58511c045a991970ab84ea0801b093d2b40bc41538e005a25e6800eb16b3180bd2f31cc0be825b6e069c5a8aa00696023e04912f80b42894e33e8011abf09601ef510b600d8add03407fc4c46213507ddfd019459081012aa8a37c0d5086122249091d7700275ca76051c2635442c38e912416a62f01a0ae141e12013427a034236d55ab615de66d3200615ca208010ae1270016d4c302053447dc3034a07e3e00caabf22009f0cd350017ab6819007d3750a00082da0cc0ce414168054a8c8080a8a47a5c80952cb0882b7cf1916303eab538002641ef4018113f4500bd8de82816660acab0abb354a3004a1f27c42b54e11ae00d25ee1801f34f27685950bd02826a06842605a05d92a01e64b09b811e05b7780c506e0f802ba5c5fb00df5621480f0a2955c07ed15a8015be5ec7f02ad2aaa280f31b16cc02651834002ae3d60701f0452a2016e95d2e409211613003cc415dd01c34ea1580f09b26780934e8a56148c8586301e64a20f80892850580a6c38ab2059a52807087b316ed84e3a353e028790b96601dc6f9b902db1880a816c01b2a8091010b3005c00741c00b522af681561661f806392d04e05006a84502463c251847ea6923809d0d90e2058e2e83701f01d4d0814d00744c070d1098203e2818ca019647c3780518c878c009847bd001b898815007c05af410b024c1442538db314418e7c97101c244e2a80b624118047f1010b8156e02c4c09f4294ba04391bb65803ad2a84e031a6457b00ab4628204cda2307c033508a56017a9284300c34745f80e584a66404911c050050a068d9
private def patch59 := 0x1b77bca000599acc6c2dfd5c4040576e8520003d1ff948203abc0e42c404cd9e04eae896c0272708dd011929cab006cdc140a01ace95e602cf3b95e813f281a800399aaca0020cfc05202f570e30823a817404002df705408bc6ac3c02263517302000f08102fbd0d3622750bb8e9000c728f08087bde1000ff435c0200b44570d03d55666200142e0a504bfcdf52a025ae6db10c2b4380300d7bca0000695e58121458eacc1006e73ed60612a1a1bc09f8d8d8007d4a2882107a5c54401cf8099400ed93cb1015602a6c70c5d1d01901dea994e08825d8064019a98ec10c3e33a5502039ac61c11142f25017da998c013c84ea9e81ffa3437830450d08407707ddd400ac6f0e6002ebb93e02d5d789f60184db5cc0446018150039108bbc0ce0074de017e6b2d701fb7241f805832e85410e037004007040ee60b564f2d680f829998004f8b05a60832448e40b8655a1b82150540e00c058b15834d2196ae01b261f00090ab790080f1913a02151c71e7e10776a8e0001c39e1e40599933da074c9d84f01b26f47f8434b9925403cdc916e07aa7e4d809cc6ee18820889206400a07259c1456c75890109696c685a126760828c598a7217fe3601302a33272e0149b1c31403d5b71a403f6d345809fe5fad501f28e02f44cd5302bc1558c1c440af35b62401f28cf04406e1a594c04aaa31ea03aa3546f80d2b3744428b159ba2517e272a803b90e49a001eb4b4044a40c0c7a067c80975000e3454280bbb3d0e04a597112805603ca3703a42807101c603b5a80db50310806547259b09ab578e20493a139380e90a884c05c00f618028626b1b00a6aab7900648bacd602acb7d9d03a011278008a863a242a1d5da100512aa92e0a854dacb85d283a28803597fab4221cb4da401d037f1f01cc8ad0c00ab4bbbf20364c200c03762f83801c21441442b253a9d805e242dd4036b2787c810a87c91c2bdc98b7600c6c3cbc01c259a9d80b28879902d5ca8a0e068c42156037e0c05b81798bc7240a254f82a16fc2f004023d5880f04d41029380564d9c68050a04a0d03770f800854981a8040d00d10f204c027a1302aa06af5018f1da0780d38879b604701c21c02fa3b08588b42ce4140d74500e846a41fcd902bb4368e014ea2249c08d54b80202b0a5d6600d15c40e04ddabc0d801d16f82406863085a017f458e1859f0862a00bf4baa20066249c5d016536702016a1b04a00bb01baf0066e240ad028514ae8007926867006415910e04aa9886b00b8512b4018013c42440196415000344ee2801bb4b8ae80ef2961140c84810ce104c9759b088125312809a8bf89003c95e83810caa1d5001610c50e01870133b00241392d801584ee18031c00e340148a071d00c048d0ac05520917e02933f81080f90c579c0c380c0e005dc0b90802d130e1e893a20a17003814f03615147c03309b3162f781192340c04948eba30149c8346d02b82b86180468748180631350d812a895d0302d21e85109649072f80b4c8a8100050a107e08d04d47900d521a4e82b342f1a800f2759ac00ed444b1816a0cb08000213f0020552534b00a1f3e271805ea731900a2cc295003769083409a34941b854b17521c206d3891e05046588802990b8938006a404c40a683323000909b852029504e9081311155082754fba2c01e69842001ae45659095f8670d006610e1e60546208e509c52f0c080022631400970d8020014c7c17219e73d67c008380e7680ad437848138a0b5af013a4940b80772530c82970bb99a144a6a0eb009d42698814b8f001001e52780a03ca7c844
private def patch63 := 0x144fe8fe032e4934105be34d0cc05e14d59e0774c483a048c18436022096c6980c9dafa7001265eb1910371d3920567b596e02529ddb4c0684d8c87046f244830a3817313c05710b5dc1542a767e03dc5a80b08493ec2840741ec0bc04ccd35fc0b3f6b600817734d6440c7cded2a042eea95203cd4e2d0822c0e653c0619ec93a00b6ce65b047803409808d3a36e4090cfc59803269a2c5045a2b0770190b5a16c0c6cbed2818ae5d81b0a677460884df16bbc4032dea0e20714bfc251a7c0636b00ed39758411305022c075eae4ff0c1943248019633e0340f20d63e007f271d90020a74e0280e79e5b24061ddc81e0262ef896021d6a2e081ceac52bc2fb92a08a17822321001907428600eaa15acc01b5dc19a1002ed0ec01f0694e785c128c5fc50a0c78f205b461e8a024e3f14e014586aadc3050e680817447a5d20c1e2ec490069aa89f40839c212003bae286900805ed1f813b3611540760ed55618186544b02a05e4dc01c805483442345a5ba020ccc5ea09375712c02108411b408a9b4160070ca1ce000af333618163b233600855b21920576c7cf8016e4b13d81958f990c058dbc9d6139cca5ae084003768809336553c0409b5a7e08142dc1403b2192db09e682c6380205bc20807a076ca80a066b63984a437330c0854ea4fe07a47380808456f64581f396a10c0365b899a26d49f82013f60123e010095ba400aa12e3f0049ec7514009723359855f2c15b8253da6a4000a8db07b01946b22101d498d42c0ed8d501206da7256d03d017e6404b1350058085988a4a05ee9b57403214d893007eb453fc04756c3c806961e9d90a8f586a50579a9b3900a7832c9400401e29e0324318e585c508c5d00c543dc0010de57e8902f54f28e84393085e80b111e34a06fe6f4950ba710e620daf100614478d3b3d4060c9d453018f40f1c05c695f19c2c09368aa0312c682702783d2fb01c29493140aa10fb6414bcb5c0a12a9328fa81be1602d020999381e03f4bbcc402e14b48605c59230280af137a480706210f70b8b2120f001a0479f007e57881a1510a94d800de3d31f85a89ca1182d38e686c02d8a01d40345202b2082830f2cc0a95470bc067005d8203620169601bf80526449294ba6636ec41c5702e02c6dc013e82584c0ce486a98057e964cb12a54de6500322a26b40b41290f001e0bf86e01362fd2084162fa3302dbc0192206c43acac03231a8b8813327a46c25116d22a0376b38d6010f5ea1084bdae619404f8f2c3202f6316490ae046001812b29b1580cc04a29a021ca61930a0f55e6200ffa994ac04bd74128367e0b129029a260eb815680277800296329a167e2e916026a374e30176a062c80d782806c02cc05e4601f55740f817289869002b848c9e01900a24e007c55eb2012c9497a407e11a34613b4a7512135009e1180d427a5bc0d088189e169e050040028548b501749d13b425556612405f65e123022e50a5e814da3930c021d1a3b416843040202f53a40b00a22cc02c0cf05b0fc02ec97d90009a59a6300ba1ac80c2b010b05c02164a62c02f52aa95840d8ef8e40a1894b7414689312e01995525c914a9f24c40cb81395c05fc65c3e032c19029009ca695e40be81da82052c7a52411f32b4f3818f8f808c03c55e88e06364204402b50d4c680ed26f4040c009a17a00360e22c024247a7401412230ac060d4d8b013ca73dac13141320281519f1170002472c3801648f1980ac8026ad80812a318c01241443e05f241051229b0c2c000c68318040978f91fc1186a0d0109b512ef600d9a6a1dc071132020127e9990500704c09c046f00d81807812a012033c8a5431ada2420484c7a0f5a42b50009d605a440c9c00d147cab007227c294651c4e3de129e489df00ec256f3006ca781c429f8dd8c203b2109c801c34725d88762750c408510d87800f2699c0026e09cb280048a37c009f4d28b602ca9349c0ac70d41f00d1a044ac094c5cac600ea9a414122639c72015b8062a80b000e02002924d1bf00573d4bf8496a531480adc3d088124892477022407cbd80df8496b0221d219a204ae1b94608aa43c92015389d01408dc5eaa8014491c73023a35e1c80c80b36a023991799663726594e
private def patch67 := 0xe28a430200b09c7adc02a0ff01f00bb7fe5282062aa38410405743e05906e2d0048c1bc230145bbc2084e859386c04cedc9dd00bb786d68081800c941049469b4000ed5e5500a97b6ad85e6aee1c40535e929e0298f98bf047b1a66681922b48c40665f1816153ae94b5047013c86822b81a5d806a9ec95207f66e9e00c1a4b2730a0229200811ec0981a08c85f0100c114dc4a02339023b02c3ce2d2e073607a6a044b3866680f43c90880004abe16178616a4203b83c308061891a6340fe52029808cc36c62043e3866684ebbb9394079dabbea029038b01014c7960101f99f862031784f0c806545628503a305f228609a291d04179e593e07b89a91503456327805f3a71244066c4dde805c6cad7d016e3af6c80773856d82ae1554660488c2a0b029d0275e05a72f94280a1d813d801c2ec8db030b3353801b92cd454007cf05a2086a40c9c020b71e42802e186b7c0e04dbc1805949364b03c8248f0020e13046867b16449402dee293e01706aae1015a9dd9e008a4edd461560d4445039634ef58986b0045000b5d28100122e5cff03fd2e491020c93c2342add9a9d82546d08c40c1e21822821287a1a0292da02c014ea8b66409f96e85404bfb794500f98ed8f80618c0808041a0901b8197adc2dc088cf3d0a03f2da82601ac2eb570475b8906810304501a22b8d9d2a040b1002a05e79e92340c296ca14031cdc849025b67e4a00b42de8482ed50c0a40362d7cef025126546002bb5f5500e34f12f204c4c9d0e01594e52d80082d289407f8fdcda027adb00b0be11727f85c1a2d3f029699806a072c87cbb02416645901bb0c676c0f8897092077674c0d01f367e7280abb630744ac548b74048ec8cdd00026ce540037842abc0ea0ce1fa15e2a21591b5047e818575ac1164097d8700007844e01c00de4013684633374b80d0ccfb4a0358cd04c082e2794980373344980e78a4a101646621cc02f65480b01891067e027f15db660114d18701b2f4be3104c72f95c42a440748806e658d4d037b2e49680bdb2e0c00b00a642814ee21248020061c2380943203f804c97aaf206069d096014a6504b851f9db8802b295289c273c3f89202985647180641719c803fd65b6800f8ab5dc0087600aa0104af6098281d729d6107ec58f80923572da851d2d72c80d08f11ac06ba6f08a03900945409ca8490e808e9043e615529a543026c5607500f88ca94009d4ae41a066c14d8f02e94b62d885ca1e89442918982e030882a1709eb5c825012729d4800dd8239a4056a6f5b80b6f2520681bc8c316c018d860340536a0cad0a3d5309381bc87302c0761681c802d6a55a00b323962c880f3050602af919a4c16e41903c0b5b1b673011ea3f67020b58081e02aebbc7513532a80c01ae87138006617106802f4821ff08a056ab981652410542a89239ea02bab882a0a474bea3012e2445680d504b00400e2a09a40281178f285a38bf10043e96c84600a6b707b023a3fcca01a100d14420e53ab32020a91dbc08813dafe81719e02040a1889b840078b501703370ce2a81911350682ad9060be06582fc8208c457e6288938938b00c64359be06522302b00195862988eda900100b08f38dc1648208770b0e1d46501599f216803e138ac400b223227001456a3b05261b16000b98a01c410de9896e030919e1600a3a991200bb0681d00260246082a16194e4800129a204489d1717a0178a588100c121f0181790412080bbc6007a15bc120e300d600d0380b504c7d80a3cc81f60564638240add21c02817483b24c00d8e038e05d202c1b023934ca700c716371008051297022de621b802543cc4e81391b12f026b52409a041c8600e01b34840581251095a82b2c1f0fa223299c160aa70228501129fd1e005a4fdab6050663c8500a94c65f95269db04009dcb39ea055c3e0b802bd1d80b81608bb1b00588b136c04a8698e5026f0eca700e721f2c407e5098460550278db0165324cb902ea64024022cffaca01be80155027f2a44c853c9023d80a6c5593a032c818eb02a80900d00dba1705403ed171c40394331960a9d15431093815e12c0004f7ab602aa878d201f03ba6000ac8726ec0259238a604226bcdf
private def patch71 := 0x11152c8ae057adf99e12747980581aba64968002d9f4ec075ec609503eb452ec80c22c8ac030e518204205c6e70f03336d8430a438b40a82df98c28c0014dda2d08c67cc8a822521b16c0799d4b36076e4aa590c5d180b502328ea50c0605c93bc071ac8c3801395fb4481d70d99541148d912a07c6791dd1c5519c9b81e80e58b00ad97445400c83231002a836d5b801e989bfc0c48885461122f640e03fa4ae81021d9ca1f40c4915cba0808920a20c3324ca78031bc93102ff9280fa0446de57109977665e013b3585fc02f586ca82874538d202195952b816536307c01912cd7006e6bb4bb04362c05f00e507dba01030efa18114a93eb903036469801429e3a602f0c5b4080520d196f0c02346ab006c21ab10102cff820270ab545c02e667c7181b31a58c40ec949974066cb6177012975072059331b2640e2945abe0284e454e12b669087911738407801d1d49b4072e9856500bd5f520821901b0940e141cc46085a0b435136b43aeb020d9392442adccdcf8081e4b4f704221c43d8176038a00105412a12275a90122014721f6800f5086b0c0fa4cf23c012cda9820b804b8aa820e09e08c0385c79900032e445f02534053701c68d07c00345c317407028e95d04032642b0a0210e2502eed1307e0434d58c50381246f4045ea3ba240fc420a4e272a910e4016956b1a851fae572003e49e56c03c4d48d502003a93e05219ce9a00f4cc691e07c84e850039a1fed101313174280d28da39c0338c659003e500c3c00dd3314980f706806807626e07c02df2f312017d03e8c02525014d60080c69930313534590174aba0e80db83d35e01b8bcdbc183569c1d81a786d73c28598420c00c28a25901eb6480a8180a9819c0f0c2602c1192c815102474c2f281dc80a2b00174ed4da067a2e1cf038d3543f81c30db5600790844e0057c5861513633dc6b0153ac1154aa7d362e806cc6e0bf01516305f800fb2807c02597eaa2043471e22036d3106081c60733782e506402e07103a8c3037f09a8981252d4230049d8c02a03f8b9cbc03601c8a2816d21f5880e206a094433ac002e09cd0f12c09209ca80406ad7c82205b08455e0b312b6ad005491198c00a98397605669c8b603473682185b980f3084a114c07e2202c101402a84f84004cf2e62bc066d709a81306bc051036525c130177071704004d7f14801e2bb4e903323684b018f9d817424f97594410243925802f0420550128a9e0f80b145cb96134a985ae0a4e4f689853f16a75807407445c014ea698c1a1053c71809c93a8e80d541693a047e9913d01c058e08019c90c338048d6e09c068e3d80a031426e9301848ca56c08954a8480316af8b600683db03010ea921b80d0c1b07006405981b03150d49981998943080cf84504a059480c7f0243340e00497ab04240ba4c522403b6a8415022a450b4019b84d1cc0c9095030041aa240c00e04e6c1019a82200008dd2f9a004e890823008331d07098495e0d821f122b5a25f82452911a4083090181072444202530312019a326230246390c0902aa635f009c41f37800aead47c00c05682381830283b402002c44c059c2c14e02fc07a7500991f66f0064d448d206120e86502d53082d80d7a3455c07d84cbc402745a5f001ed4927981750d134006a8e7b4604468f8040a550bed4851f9d34f0441d0b31e03f68a50409d544e95013c1e02a80b6c521ca0230725bc08265240d047b25c48066c12f05e05007443402d90a66401491a91b801f8e4b72059446c6b02da16c30811d94d5dc28b47c330058c1a4ec08c63e8ca00aba612942994a828402ec9688902d612a06815c1122e007b504a0610089e4610207036d804441577642848f2a1e041486c0f02d10da04805ea701802904f3122005411df301d0272d3014e9631e001d86ebd4055036cea323121cbd0d3b1952c0077d130e404c86f01701554a81880f41935a808d4f506404407c4940a0940441853d9583802ab8681421476724b601394905a80cb237138099cb19e004e84ecf401634129488af9f650803ac26bae052c070e609ee3fe27803ca5117c031115a0803608508708d0380bf812896a3700a8c04888022c8fc48011c42289013e93d0740405121de141274891
private def patch75 := 0x4990e015823d0954e40790f65ec0544ace8001c014b8c0207a5b58c0659f29ac05a4dd57c01277c68f80ff156c101075410fe08789101204890d00000203b87000ec186078069ccc1610b48666b0011d37d734102937a5007c4b387f02c76e0ba06209c94e40a84ddd920746b0d8b04473ea5c0548264a6c0ec97d82c2520e551304104bc6f8081b2b97c05f9eb92414d8e39520b9f5d2898147b765d028f5da8460212bfe79037e0b7398106b7d6c02e657e8a6053ee483c0374528ee04f734883410691c8a622f2edd2e02bf6fc1001d2ae00901150a00a0039ec8e2f045d0762a848e848bfc0731d59d017b693944030a6960705b522484c0a0dc1886075eaec2b0c4721a3a85df92a81c00cc795ee027c4ceeb036c4e4e401530d3ad42821cc01225205daa80b6d25922020d1c80c40a35b608206565026702d2620c4061d87e0b007cda1b7623e888299009775621805d2bd9b40f352590a0748535ee00223976301692ca7342fe8852b803e684e9302c31154804740c8b6c0fdcb9a3e06e08a1b8004973628819b2c05041008c31002768659a309b07024600b038d0a00efcce3120196e58160a8269820048eb814440ba52742000acae658038850e0a0100b6233c0f2cbe2ca07982499803d3266b58189a237ec0ab46750017ba2e96b03cc3a47c11023474d80e44c5b7202aed6d5300eb70631806f8aeb202fac2a27017b46fc8903851fef28446b555ac03bc4f584051ac9896023b5e6d580392419f409a830d1607840fd8003d41cc9f812f3005ac08dd9f85806ce34def03d42c2130407b6908c02fdb112807806301f0bbe2b87081b9a4007c26f8eb4e0256e8f9e902636186581403050606f48190be065e671c9000d0d752809532e4e4095183944152ebb42503c71c607856521776825050f4a806ec7ec8a03be1a82600c1b234302ed08f8380130cf492027305726008f98c9cc03359b85a05f49890603144b25b0138acb36402b9980b231e0b31b803872d64600892eb5d80df849a5e00443fa7d00ef64c27015f296290089c5e49a27381144e18a764c04818ea2c2e4087828ca01562a689701ff5e61380b33073680a255793203d8bd01900312bd34001418598009955f90a26246298700b742f160090b0f0c40b893082203e0889f1001b5e49b81b70a83e002897aa46066678c8c005f61c4505be0cb0c400d97f1f0026c9d9d7136c26c0a80f827467800f565aea16d61b4d401f35a6458152273280058cc1c7602beb88f503502bc4985b38d51a809f495bea015e50e4f036719609801a2cf5402d24af8ec056096020035b10649843da8e69009fcc1b9814b6a249b02604c29105ab84826401e57590203d0ac0ce08f15ce0b09a08853e805556e01e03045222c1a774e634016022f0780ab91f838000caad5d024351220019516115c010d51ac6020a7edf400b5500c2819f01f1b00cac9585e105eb4c7809980351380a586b8bc2c5472a0612d474ded018c5288a849f13d8682908fbaee24be7bd6402224ea35850f8c97bc004d61836101a47622031e0ae538027ab333c0c4c5818a0260a90c6098f4d09e80be1c8758063d3924e063226c6102e33164b80842ac1c42b8095224049a900850b110824a050f25901c054d4a13c046e00dcc01434f882815f93349c0c1c1103404bc63d6b02324625d012a0df68828f5109421008a4ca702ae3046e815b99c0240308fab5805ac36cd9028a39837016b81333c24a8f732c043060d7600b54dc6801209ef2c421313d8fa24b40917d09cf47a2d01648a629809ace012621229acbc00a848496004ba7317c000d3a05c024285d5101f243a4184b2a5606005f86339e032a9082f0031106f480b624a06c08c4f10ae034e888cd01881f2dd004425232409705d292007a9783811a245235814e9080800a3c5d9c6248a6b49a022c32684005e8ab750073cfd99622da6d56a18a846a7701261a405c091c39a9e14546c8ba01a705ed601128525a408d0da086042c71c910a30124ac08152303a005e8c92dc047c58cf2
private def patch79 := 0x190a50c7c03574e32601cf07aa1411b016ac0002af319600ca7a0c1001bb8d8442fe05b44c148ee996114792404d0211a4a3ec07fd58d3e0790a0da204093f0d282391072c86ae5c91960298f843a02c61ef6804853c15b44208f7dea046c2a6f403e92090a85a13470380b3136ce4081e960ab12dd6f03e00edbb54140edd651c6071458e5103f6432ba823187122c0f655286608746091b0ad962ee1822f88c13810f43a2ae038cbc65a007e31b7882188d455c09fda8b18210078edf042e2769c0467b278f40768cfdaa08784150018a255b4a0959b3a5ec1060d0a48258ed880801ff73a4482128b455c0868565b007246ce0c02fc67c2e8075bb521402bdd4222002ed91d7092f706c2821c9011a41024073181658c48c0090e3c76500aba68a6410a8a60b014dca5a4201876ecb800a13a50382935bb012000cea49904160d6a00909b8403450b85212a067a9e5c9042f0943b85723340640f20e7b04130e69ac102fc50af900833805584b6ce64c0073c995140c211684e01ef9b151c2969b08f224dad6844040431c2e80e6149ae02e3d420dc0762928a909b65d709016b9459b42085b32f80342dfc600b815203881cc26d2380c5d4a33a019ee346400406c8b901c90117c009e0ea4d805bcbc52c01f86cc210050b861482f9cd00821448252a509714374381ff0353500bed293bc114edfc740151690b9809bb742640ad0b74ba050ec78de00c66ec2c01f60de2d42b85788e00694a5c840892692b1805baca86c214c06574010adb44b00f76d02c81d09246042f10c888e02fed5832003f5cafa00ed1b79d406b5a606c05f2b181200b26ba4701e310936424747053e047ac44d40a740953109c21fe07420700ad4613dccac5901454e316814f2e81280b90ccc04003eb55e513b323e6900433374406e84a89a403840ca82038b0eab28012821a542be143976149a4325003603e850813d1568bc0c40ba37416b463134026d55e98007ea7d7fc0d54c8a5a07224981002dd4fa57811c2dc2f801798a21012d6b816902045dc5501cb0150bc2e14561c0167c7aca508875c0bc88072048e4614d8d8ec22085d65b02d34e62400d32fc17806597f03a06b466c2d0aa3480b281b414b008099406c3e2318bc096022433f07008d2fb2f42d4cc4890146ca9cff029a28ef281a09a40c40c3cfe12c054e9d41501e23cefe00689649244c64f50ae14709bd5f02245720105a615e1d0028d62aba152c701af029b4e21980912f01100b651a8d816a248c93028f4e23b84d208a8fc2c70baa2e02b6b50e502ef4220185a78d12f80d30890fa0512715a302160ab0f8053a6471c018d60290306642a48084f4d6dd012aa7b2c0299511ac405a2858580ac10d6d9814f09e72c655950a802136b58990265350d7844927d6340bd4d09ca05220d5cc029146a2601671f110801452fb40031c092220040498d7018f10123c69e11a94a035896d56020b4e25981599225d82a442d35c0454465d803132221f841e198810043159022055e4e96500605487980df94c7b823554822a02ac721d7007d408e4805e1a07d8246121b0e045e9441b00ae0130f818280630807acf132015f049c2b00b55500580e897573026dc683e4048e894bd02154885c802da9137c0a60ec10804169444f02424047e80f52403a828c51902401faa44350ae801a6c0c7da90038c9e8f686205dc3340501a1274eb816489445c02b8b4bd605c04600c004f5223981370656284021480ae03008795e02c42c432017702917c0ba85688004767f4e901164c875004a8b47ec0b586a8e610dca0c29126c33485002623c54805551228a152266c0f02d809a07011b1f82500984b2a5812f093c5b0aa02b20400529df6400770d3acc03029242508693debf81041f82900ad8480fc012e98816018847a0f013d17f16805a52280601c024dda029724e34048523d36c0ab41e93604ce2f136029425c2d012c9a512c0544fca7a039c8349d023236c5681460313a001bc78b9805124945f08d848e36004909874000a8a1b72004e9285701ae3ee6f002e23b3182a70010f011b6141cb
private def patch83 := 0x75ec80dd005b0079885edafd10c47953eda40798c286403c361a50063a1bb0502d8d74bc2078846a5d044e44e3d05922b290449e4f35ac08509b81501c75d9468e339ad03810f1188e805f4e088e087e7dc4581c12ff5780348c8e1601649c2d6046a2e222023a8503640679ed0cc06e690e3103cd37f0981b02fa6400ae8ad5960734a8db6039e5c49f80baa9bacc0c7033d6008668782802e80856200c980fc2411bc2793218e01507b026258b35020da4b104007dc7bb20538226d603d92050d01d7aaa5782065b641805fa9de4c04611f82084f83b533c07ccf15a42580df83c015d41f6b85db08a8c809e1c19dc289c2c0dd00337922c01b33071dc289d6d496082c0d19e133a09b4081fe2323400739d021206f2b412d035b57ec484333c00784f4488bd40854578e9006b1f57801cf2af2904325c52f0086637cc91a16680dc0096024ba40365a73d0001eeb42003105a2cc017f80ca0401759e3f4171c5ba0200273a36400adb9a2800d7129b840004de971002273a5d011db6f12430902794218101214408b17227f85a12b653c0e388b3fe13489a678023f6ac87020704b4340401ca0ec0344d11a0006d2dd6405d79ee58c0e611629807fc57c0408a22f35f0026b823902739b801c076e8889301e76969882030550f823ddbf0d204ee5be79013e6b4a301509e091c0c44eb40c10e0bd5ff001f6e06b8888b564f80d354e0420044dd0080b974007b01e397f2e44ef4ab21c0616af07700ac6a08c0055b4b4900e38e8a3c028ac6d8703423d0ce8012b5a2b8439d962be046ac6c8b0973646a801b3a1340462b1a90d8079e0241813404b45c015a0d18f80dc04134606967c54802425f468819b23e3c02c913404001fcc356008b867a0080bfb2c0942d90adad201e83ee8800e46644c00fa30d0580e3451a58075a07862135a3f83b018fa53204079d533680410bc8f702e251a4681ce8d02c40e943e0f4063e92c710b42086d5088592c9cc0a3911384067a0bda7014b6168080192408a00c35278d61712428a30b1547435055d2901340cacf81ee46bc4952d03631b29c01310208b8034972aba0324bf48902ec410a6051da476d82648ffc340406931c90a3b59021013a2a12b00dd85311e064a7c07d006202935018a1f1378091d45a62062081400036e0ba3801b18f31902954debba06cc3401101753870f81b40251a806e529b7815c6840ee0059584aa08632ec1e80ba4e823a00dca21a0032031a5901a68262b824704e48a46660511519c452a99811b8df8102008bbc6200e4a617b03282e22804972d517c04609cc600172ae92801e64ceaf89799cd2280a38e7aea06504fc8c024d4de55803428e5e408d4c1bae118ca954a00e923d19041b2bf4380978c0382014aac53008c25a6248478ad00180cf43b86e13f687597025e3e6bc816e9e717c6c901f1fa04bc76d89015d57e0780b52237002aa1021ce030caacaf03330442b818a1272e80378cdc120318aa854016c5584b04442c2058021541ab6035618e1102a4098cf010b2700640a400f35205906c0d4019442ccf818b0b80580c1c8d822028aa4ce30b1119a1205511db344027958850140c83964027a356ab016015e49400f54027605d62891302a3246b2045620f6dc03d938262127e3d6020aec1be65817413c09409dccfa7201a09dd1402953a60b80d615d7380b98299a4150a7880601c348080812793d6000b7c1119605821ed1c01614849a0408189774247d4006013ce2a5ca02df0a44680d2a5b15c04692f1e804de4f94a09894bc1608292752ec0b047218c058a47810015e09ef2014d96f224092c19308052a60c2f01cc47401811980c644038d2322c04a07489900854d60785111cf3a801312c9680146899340a782ec4100e721024c07910489800ba8c51001da41a05847924b1f4603491b90240a7bc2402171b6b880e70de6600250f1ad02544190450a2f33c6684c02201800a505a0d2030c32da7
private def patch87 := 0x1a53316800569e1b64139cf8ce2032b4853f021328120c0e117137805e079ab30c7e29c4f02071298240635f09ce050ceb8c104353b0a60159809b74042cb2e18089c3057a028f74a4785103c30cc072de41d8082c9a01402a9654f98166b8a14c2415f00d2158adecfa015a7aa3f063606d16410e4e49ee034e2bf0001d517b7c85daad52180e118310c0312ee919090539f76814d2c092c0f4d44256059cde44a03220e34f061a92b5540439e686628726e08402a86e87201dda316c451481614e0842768ba12a7634e682288b608004fdb0bd2005ef109d005a4f755811f20ba982161cfad2183c5513b007c6e4e581c22dc12c30e83c9fe5130d2209019c465578181a3790010fc02986031eea474041d37e04014db4553c2581bdb06067629269043513a6202149053900191c130e04d0dcc280a5f313530184ac06e00230d75a2026e852b302b65baed0001ba42a80e1cbfc0026ca921be08076ecc28185b141fc0c558611c032e99a8202a70554d01e996963406a1c502607e2720c102eb2133a02100920c02fd47daa8074e9b80e00fb728498105925acc0d5d6390047d06312303f236a3801e01be5980e893388a071a9dcc809896de9081e19a05c021b052da8054ea59f803370851f01671389a8272c2fd7607ec2f51d00132b16082058910900c956c106076207db801656f01e01fa1491600e8d18922022cda11400bb6e47305dc19352409c58ca16170295c59014e4573b01c499a6506fac0919e13b2d4c04129055eda8169aea29408d9951b6076063d220be00dc6d01e797a0bc4fa42e8bc02bad743102af5f43d8102b3134c0f382521a0178d54ea018e5a8f10028b553900d013d04617864bc130b15326f28da08a77980b48d8c101282a3e1903ba2006585da8744102b5d4ba6401fe61e800a503212281b797b5802c0c6bc0600266967b02fa4fe77890a30e1e8033d78b480470a4db811215070801c816e37821d5703721202c89130b8536021014bacd0f0083116c1407165947b030f3f4b5808ea8a7dc0b554a07a04783964a02cb50a7780eda657ac0e785d0be04eeae4f50b57100c18051b2913400a12cc38065a7e11c038b18a7380cfb0e03003f56ab1a159039dfd029555a2081112a35b4063940ba8156275dc402835623880e49b88cc08d916ba8070e1109a037922a4c81b90004040b0118aac121c42e6203810f42c8ca730023c0c350c1660342bcc1801d65ca2200efaa658826ed4bb180294bf81001d55ba5480022f04700dcc12956167c6c8720af34640381b30fd2842c8c22af005ea4d5950a261e910812f9657dc49a8aebe0018ab90e703620aa3000e229f5182d602598203f6861c401f42970b006fae91f4292c17c1816224f540031e35222806e2e415805054430802764e23400ca59a7f0099ad814425d953a6201a0a716e02460e2ff819695b0a00cdc109d205109503500705b423806c2d410409449a3ba16220413c032f2084a819e89600027490b35c03e0a5c3002374ee0004bbab70dc08894002a04241760001633dcee017816641c0c70920ec04ca94407095b4faa400b52a232447a51a2c600ce6160b121245ca501900550f8084934930019ea253400fe2ff00004cab10f00b44ca96213bc291f10b0916405017794504c0c10610de05946589412ef1d06a00609f96ec0b4cbe05c00d648a080283310a1841fa525880bcc0a10e23e892872004c5241d857587704c096810b2002ac6f9ac028638229010fa2308009d0a3a8814148a06a024d37a88806b27b07822acbbba611563fdeb00704c27a00d3a3935005380f3ca313698cce029a2566f85059c14d808c4f019014b665cf30ac90b20c00268b47a40b0c120f202a48892309fe4222b0438a3b49040613094c154645884010a3b6be01398904e047311107802f48fc5700644be3a015c05402405b91e8e603fe3258d0272162940061a4436803a52a012038c6b95102ad1420b89578741140a1017a0c20f695031020c3c229007a1a262c0830ea8f4115a535b0
private def patch91 := 0x2314fa50903451455d80024010503144e7a8c06ec3129c044544e74819bb7020428dd42d6a00bafe0980c6837a36010d1fcb900cc95546a02727befd00ac2af8c0110bcc2540fa91eb6a16fa942280b901fb3a0054beb21431d0940d008168019c03ac5f4588085bd248c10d0a5b240130f610a0ba160202003c3e207009f40fdc204b421ee80a465db290163b8203411749989228c23f82f00625b9470dd0a9563820cdeb04008806cc6e13372cb40045fb956d011883080a1644cd103037260c50051fba103010e4bd1cc0458e804802112216f8106b984200f31421d601dcf103403a03aefe0985b0462010b409ab201829cead044227c0080513c10140e1c1248c0572d8c650113738a680273bb1dc09294ecb406fca8163043b0c42c84db3913a80e94d1bc837f450d6100327540a80813a12b40c957ba12029ae48fd015f72a540052ba11a0008108d640028e70b801ea3d74f01291e5a1c0c498410e35883d28802256d06001b12b734003050fd4a11ce216d502141735a06059151f40d903ac381668b28d608d0712298502b5f2d803c5c38aa01a4e203f01766f80101b429c0f01024278da1672b202309096fc0e85c99616dcc8d5a19b015a4c1c7710aa648e68461b7d144246038d8207dc4d41e013206b5d85e81294bc0661ae11e07601558a096d69a8601ba9117202e9cfb81003c698a39032a432d780b49aaa3804bdac1c003368f65802f5596588d912a727c05c94ec440664a28d10aa137d1688fc9559e009a183948070c7111e00496a65a80f590aa000669653ae116e43699013f644a505a6a4b0c005b8bfcf60252c5166008066e8700f22da64c0d1526054063a9d81e00316863e842ab383280e90429dc16ae7053702d950e7a0168a833f40e7c36164140a3865a09774431584f60679900a20d640a11d009a80028e57641816183c8440355928e007382901303971843d00aaa3687887757f0dc16ae03579125009920809b31726843899084e06fc2d9040b940c63f80a13043e00de4af83a1078c3cf4003a39d26813f2ad2e00e141f992116cc644d0993530d901431fd7180b75182660314b6d3e036c27c5f10941209842df06d94a06a46cc2603561969a0122abc27c2dec1093e026ac008402965125400bb9fd86045c94eb3a117e6064c0b790701d0cc909294c08b95f85e12d4af95801462e520842c2f13c44ce094a5e25e48a41701a52e718811eab20840c20e2a4406a05903001f236d0405562513a062e17b094043a35e21020a452dd8072a0f8246b9c5335a06684bd0018dd0e72901102a71f02d0c8f16606286e4260a2949cb1807a1e48282c045f2da117a5363702664ea3800db2bf0b46509698c6040ea8801098c444e580f1aac14827a52330032dab009200055986c8031acd2e0082147888136c9fd26028e43665814522c1b80879142b01308a191c000d54e8881651dd0f404595c0500098b005801175288700abaa603060815b88215b61bd4800514c6ba00cfa5053405e9232d005b60993e0a741aed181471cb42c0941101b8057408d6800b553e5c80af29217c49691210215663315c01f916eee8416a983140899218d4006ca6ca502224725880f325f004042d47838058a21d290ac42f20800e51736e0091c9831205be080cc021746401013c9af3d00b507f94024668549200f95041b88ee1d05c406f9290ee04a64817302dc1481788e124a1ec08451308805ba08c490a88094aa815187f4702b105a950016c9c07c00814e43680d588e7200574e7b021402269a202353767881500423d049e0c28c2153001900024a38e0f054f12c0ac01590ca9001a89508c01e31f2c800fd1e92f0274d0487815422386701be3a29001490cb29824b11e840051c1accb11ae41e3c810c1c029826051184c03de770ba
private def patch95 := 0x3eb5da02843abef51c0609f127a040262b05035a6c02a823a96937440ada24d40052f914501993638280f1bc851004cdbec3a058abe23501bd7c2188237165354057d155d6189013da7098b7a29401c630f4182eb9642cc009efa44f006e6732e01ad317564064cf4dd6166ed110c00732eb8484b3b1c988094dd49c612c0f5c390ac258522016e01ab0001cd74d0608a65506a010b7769c01e9a1d6b409a180c4811e6cfe3109752d97800601c6ba82ec55d05c087c5a44b029a6ee44861a8d04c40c055cbe224c4e1c1102c25111f021e9460c80cf4cacb60758855c003253cb29805311ebc4102507078142e6e2be1b032a542041427ba8c30ccae84c03fa152db09bb7387101c7ac42bc097c14d8e05047be8f03f145a0f821090d47c0771cc814086c3b87f007953146816b27e8900e753c27a07f40d993040c3843381aaae91742219c7a8607e6784dc08b520d6f808e3477580ad993a6c07bc8648f02f7552e6016b3310740f850196016ecad84a01db6fa4e81e88346dc063daeae8003ce642300792f364820a8f1104af8c07afc27de6e0360b723d2e10438902b340ec4c4b081588c6c3800ac70459807134666c04090fd1e01a68d68902ad6424085e69145b02244f1d4417125d1be029e55ce6812ab3438803242cd88136cb75fe02c05c0ad05de1be4582f08dc9ce135cd883001c96ba0381e49c314000bca256607287415401295d4fc8491188a8401fcd953c175609d910a816048e896c8e492c24418e34e15f0a415d02ad5ea59842236606804e49ed3e048cb858901aa586f68119862a0007b58ca7a03c4ccccc08000e554811dac967c0f440711c15ae11a390068449320069b4e210081d86a2817146bce601236549381bf98946c0255a107006e67a48303753c610010eb09054272d702fa03a0c4cba019f29335808aaf16040aed509b8170c53ceb02a757041814e29e4942b350b3481056cc032039e0c25e00a29459bc02313fc0c23a0c2c17004b600ac09d08590380e1c2e22c073a1249503513d4408048b280fc04fd3abf210f45ba6c0acf0170204efaf82602d30f28e6066444993028651c95811425471c0d24f08fa071a194ac00de572d981a11804fc24bd7b258045ab50ab0a7656c38894211e85009d4c240a01a09e9ed01413e71805be81039004593cbc801fac44390b880de0189c28b00800d0c34ae611ba28a6d00ab2353285342b02140ce88cabc0068c20c8029852044019e83a5c8280d61a0816e03bcb50a0c5ac25017f18e6040d30bf9a80108c301b0ac64d40301050768f02c40c3aba0452b046d09685e407882830302c48cd5c82c062a7e843036d13401011a90586c054d7611c05d68a82f01e65904781662084c8097d449a606ce124030b530aa7805262675000668d4c3005c8824d201b62131880979348e82624f73f002184923e014e2af1700a9ad80f024356f858046e4edf800f5448f4817f98e4580d40130825358aec8d12e6310a084a68c38dc4cc49e0ac06920600d019c4c2c400d6a3a69c6909331d406185b0d900f157280855822016405bd4ea3a11aab3c3702f03466d01908ec318224956a32017e869d400af3d2f78049ac81102229638cc34a6361d8017d490c60069aa942c2a74a031e141e925380a10018fd011d2631e44b08c726005c452d2303290c80a80ccaa11b425c896416148489529032208e2901590106340b68bf9d4015eae0131b1916e16014101a6b80c58300cc12062da1b125c46c1b015710b5a024893aa7205a66845c01e64ea0f80eb14577003815207806083400408ac12d0c01858320600328b5bf4142e8d4f60225154e6810a00d760203d25af205c454c2709cf46c99817f816208055d44836159c5908b01455100980e6a5431c0b5c5a9f234307e1370a8e3884e04851517a48808e6ad605bc4502a0add22c1885609560d00a00882a005a64041c01954b83f00e7a2d3d44b881081005046fc4f008d4f05a00b881a79c0184943d614da74c4f02c820242016d0471a803b13c034022486d62018439ac400af2284d001093b8f6159439c260231054cc843e0717d42b440790405961249702222f6af896509407803352c9ba03da8649d028231e338072a651ec29d0d405220ee9b0000ab21bc538147135354039d2997001be539c402a323412806625c06c29fcb3902051c4c49701d13d48080bd237084083043b0c02f085cf002a21c22800f39e933c02652494800448d8f5083700aeb013383a4a427ecdf9e201788f4b2
private def patch99 := 0x118c2834e10aa8030e0bb647313840bb34a084f31622f808d277c8b0293738ad81823813b00c65bf8ae079eae56803c1586b985b93431280c6dbb8e8123487ef200577de5a02408b31ec0e4d90830072ca41e11440270c981713287840d5d24c900704c213a09ea768a9814aba603028e443df008c46080608ea7c24301de2067fc022c636280472c5a3603c629d14056e37d0a0092dd700407c6a70c302bf6ee86858620d9e011689f17a08a85a82b032269241002b36184009e95f4aa003ec9e4d0417380aa0064bc242410c0cda08034c8bebc02520856b09fe88272c2ea0d1c1008961dc9d1c4b18a2e0055bb73d02f4d4180c065a7425401fc6f4b1814db6f174426cdbdbc262c6c267011c51f4901ec25c2440a31b58e00632addc702a86be3700ccb9f2dc0fe813b4c0632b9d7700f7716b2821b0e4090004d6fcba05e216e8c03be288ee01f8a1008400981e5d408660ac3508537542a852800eaf00e48ebbb008524342808071d97201c883b84c08c1b813c058c98a2902aa65c95850cb5951c0dbca643403065d6c004170266a01f71a03e8093d5dc281264e3058027654f0381f69204b029cceacde05f6b414b03f415a8a01cd00e75c0facb78ba06346721e10f94c53600c136c1f8006c7ad8001b6642ac00986f24901e09e31ac2fd40d1520054de0310209638b889c0a560b82d5d04b2a150a29a7809cb6a25481db9435500ef4312e23694a307f119f6b038003fb6b1940f984909606847f99c03d22922581d48775ec0725a386606a09b82301ad5170e01e10bc4584ea4e00c8150a4625b017e03f4d01df0b04080f247381817923645b018f4af1a0447b500e00db90c8b007883680901d02f93604d3a358dc04999d11c027e80e5500ab1db4801449df82c0d251b846064c87d3c000f1514801572c31100afc55c4a06fe1dd4d0046540f901672545900e84770b410e8cc824021e566ba01952390c4095d0e3d6070e51cb401c84d8f3815f2804340e3c8e066059e11a0613203b2a980cc8c29a80c38dfb08065a890260a5d5866400cc9729480d74e00380106c70a713820107d858ba2c2d80971648a806ec458e903781787a807ba0f8b408094f2e626a26d83e0b702942d01b49681200d6cc98ca15a89a83e03623001400ec2eb03005b57e14204d6a3d1d02975047180cb2bc5a02df82709606646e0ec001b353240154a820c405b1751d20502a6808037910e0b85bd01312c0d6cad8ea06ec2143e034e0a69880d71b687c2b3d22174068a6442000df4eee68000a3b7fc0d24c000e01b4be84302a34e01e01771b754424b9768160092bdc4b006b5ec170ce62cc1bc0ccc01286068255836023853e060119a9c22c22e96c1ec04d692d3500da1112601512540e82c702daa604ec9092a0b0938a4c81759c94200d3c3100405227897500305c426017d1d913481a921baa068636c3502ea23ab604e708588806215b99c113aae522032919873815420343823c96781203989ed30011c58c1f81579b8520492104ada256c83c090076446e9006d2a04c009f0e22da04929881d0a0746aaf816880b5ec0a8c0935234d2918250a041d0f80d920631580a1889b44163437c63026841a8c00c0a6354c09b51c0a00234615ff00632b90900bd20e6b000cd529c006221f09509a64b09981641733f0081d3207c05705f10d03011764f85471cf3d80b44b5996161009067008a54c1000412a40004bb8910c202f8a1847025942e4f81519514e008a4fba66035e8b1490a4f4322680c60047c421214516e15b83f4a802962e48980e125e1b004182fc0405ca034b802ae1e09601241615c80545359760170a1c0c013241abe802104180c8b903d094052e3f530093c34edb802f2455180ab81ba4805781fd0009bd3bab500249b76ec2b1c5895222ec7318901462f6de000f8037d408ad01828033e2ddcd01f93ee7f800da721142b14498dc00049c01000bc49a7700ff1cb494446c503b804108084d0a133ea41854a91e2fc097ccd94a1562014a401c34364a81151df0400848a62bc135a0d5b5016a236d800cb1b45702195288d8018c7e94e000c048ea81510870a00a4034994438875511029f1380b80f28dc6140419131c60202571a1
private def patch103 := 0x2f0109904265321381e69e88d4100d3133c18dc465660bea5a271056123eaa80609f48f0087e7195008f97d60e859136c1b40cfdad0b602f6ce251119666b2780373eb1000b39b2ae41570ca1f00c760ce2281a11e29c808f9dc01400fcf056d036965a4206350a934c08c9d0a7c1796b04e0014c7a85c01f32933600a41cb032086c7c41209ee77621804f3b35c00db9702e015c0dc00113c6514a2861a1e4064241862606182c89c8d01806491e8130a17aa02d6832cf4187859505025468ee3048893bbd40eb89ac3e06d859a4e002e51f5301fba3d32c0c399f90004a8e3853039a39f01013b9fda6c0f3516ada012aef83e03e00b0f301eaa285500e2d5725827dc1e9ca0105754818120304824039d3e53c186a00ce9041234c7081752d37303094b6074154cd6c4a0b6429b1b80853a91800455d484e1206df57e0b19570d70085b238400419c7262039e4aaca04122be6d00813636a40f48f3a9a0696b5cf003a94829d80bd9d1ad40d3d6c16a0514d445000036deb801a12a35640e44a43ca02bae206900296e8a88db3a9d3a00ed8f7a90182826c6002d66226d8108b650740ee512136049cc299903f40688b01fa9440cc2afc90ccc02ec8368400f76b2a4803498cab80769683fa077c750d000eb67ac781542fc4800fc43e972073c8941c03c7022b28016037af84a218f8040144a823d038c310c50007aaf8c00c9c88c2805d0b68940be51322f0417b690400d3cceb8e06fc8e08103ad134ba01422ef4d8063486d3a0124d907e001f1bb57859d18a7800950b0cd41618ab4d400b05ecee80cd3354a02281972f0076427556012a67a9709ea8de09802d572bc2063e675df0a6800f3481df064420034185b400092d541d104767e8d01e18612d00efc351880006cd51c0b4f48601012996e93004c99f0d0068c315ca03982308f047533e1ac0a796a84406008c97001cf63a17818d2553a005d59298204169c5e500644931c00f5ae455423199b086157a0ae24012c2c53a00b11f092c00c59a8ea05f69f45f037b34e38010eaf80cc0889739d206c85fd2409b55e09601bc83d50400156a352051c42223032546a3481ce8650a46e3c1f15e16e2608570a1922121817126b2440c19149f60190a85ce2b7907e7e08b230525402c589910165a4817d02b246eb289b695a0bc0a454e08c06e84348202a34b49b81bd0e200405658001003ceb6095036e1d03e004e0ac98c0ca8c5a1e01d4bec2302550cf0c016b89171401988cca6001061a4103352888580f929a4d82cd0ca8f605b6890ad02e34441f0938a6a3f4034d30b9a04883de04121253c6100632cd414698127248068a31c580af638e5284eca924040215641d20674384260b2d25e1c801493e8b84725548681530880e102921a2df019b89807424a52136405c60e1710b2101c70013ca3a2b40acca0afa061e4a8b103280e83d09900772d40c7c4e95e01caab4e510684c0c781729af16005595293a14ae6fd7c127b4561d04ac29a3400bbcbe8e604708e8dd0a9c3c46801850f105809b91203015aa43d24007a1810e0022a2a69c0680f9b4416181b45409af4fe3e013f19d5302bb49b908032497d1d000c5381c85679243980b2c68a2a037e968bb02890c4bb0503a263b0034d0eb0603b68f4d709944c84084db24d2d80b742313005bc07c90027f020b4016a012304217d182c8052c5b4e401754708f84b6a583200a08d98d201909b4c602c31086c851c1db3b406607239e0564228fe01a34845404c818068c06f8ed2a600b6625c102872e8558088a63020057cdeb18006499c94121d3d06608d9a263284521022a20032555cd00a94509c81518903a006c51888e22b090c97021d3da2e81011c74280a9c251740308535a011073f8a8013d844484073c70b3a03da5a16502a717a358041a12500207d1c9ec02d08c8780a5d1e490814e02e2842a107218a03906d932001649241007923231409f47c97e12dc89c12
private def patch107 := 0x22da221502739f70c230a8b5ebe044845a6804e5b0d9f4049debac6144ac067104384846e022320245c10fcc032e048cf185408ef7d467808f3369940c19a82fe082c571e203e31fd190427b4397801319bcd01354dd60601786a91b05dda8c6b02d7d93a7004c0862c2000b7d4200932b597800a7c9d5b005f4de047045734e418156b874142f994c9ea08e20884b022f76e01823684a2600024e95ea08348d4c9034667e0d00d0169bc80638a95e60166f30c3033115748858bb235602c15a21f4044ae491903ea09af880a53a852442c9075a80146002ff143d2f01901ea2265ec0c319d1a804cce246803f248a2e01a53111b003bda640603e62c2dd031f64e5182228a00044a99ae1d4008aee08803453f31401c12ce15c2055a43f606381d27a031360e9781fe99f4d4038450dd006a4bbc360c211d87a01f621604c0699ca10c07f22a180040b33058021702d1600b8d9790e0126e8430030661e5e82118c21e40ba81ccf8176e964030061736108015a8e9e008d46fd5a05325f27f01a16b8b100fe32a69c67a9274e01558ccc7402b2530fa815390fa0c0f6cbca8027d84692e04031be2f803e35f5602edcdca7e02f4266bb03eb2de2781f892f16409b997944059064a49080c6f23400893673d80d186b41e064a9e96603a30aed3843e8faadc01b817d7800b0dc04c035f2aceb01c60f86b8084d2dc580462c88f309ec3eb30015f12f91c0ec080aa403cc72e6d00676ae7580c4193a1824619ea5600b62fea702cf5986789e50e50cc0f205f12a07940707403394649881b98f0654623da58f41498c202002b959e4081cf99c028041081d2400f2d282e02e95560489cc07d524283cf7c7006f86e8e902c55762a8dc11424e82c7095ba202c6c7cc70aab2870c01d28c005005499004005a29ecf10356362840183a304740e7c3c8000288692590b9e0ea1480b22737c80de8ae16c06f8211120b6e3220d885931e13009115fa00067e54164038e04c4f80e62a46480858fdc0200c2c4cb1193a61832807eb1017c09f12a2f206fa2b0a1030146e2481c201403c0b40f92f835b08ad2b02005b80204b1af82c80c107d34e0158c243c093e5fc0b81a191f4bc06fc8cc80121a6a23c09115fa37802d04a9880c010317c02ce931db00ba5f21180c0ae31c448995792e00889e1c6029b4de1780fc2626300d903505a0540948dc08454aaef81779b74ec03796b20804fc7dd8c081d542c2015a23c2e002657117e06801650009b62911100ceacc1940cbc9b1cc02b077a0501725569b05521406cc494cf1b48006e1ba4800c15b44305839ae1b4a9146a3e81078b20f019735803d00fb28b3a8218d6a8c204427c9a4008e5965101459d05900afd0389635348b04a098941ae1801bac728c0bc0d6118043e109f901e8220ff018217c0b801915d18e03cea00b701a23f0dd05609e117408ace13321382a2c9002d43346580f0a7b28429c50c1b413806b5cd027a236cf088f2ab0240c640d87245d60d1270a7a2e8ba817d8ee3200ba8ad132042e8dd0b0af327016045ea8545c0570f337413728357f00f41a70800f38427a809c5078f20598614a610ee51c7000cd9db6b02a6c2bafc05ae39d1300ec53247000aaa0190073d33926051e71cdb09cc4cc2200f623442401f54619a1426115c901a843aa80115a251e082f4aa3d203e49043502a13363081072300a8019d2ba560140a045002dd0202780ab2563702938c0a8635b420035192e1f4f2094809951408011583c01bc9cc9300094f839053d8b456821153c11a008c9f01002a90f08c01638e007001410f2c613788ec8408e4312e0005e26c2200a00b81a815902540b1a3c3ca2b85561251000a6c9f93e04087391e022f360868033a671cc0ab48b80a054e43c8b02bf01e0d8019a324ac2514a736e039e47d9b01d043c3180cda321ac25ad0425204ee5fc2b02053f60a853496a3440acc3808a053c44c320a361daaf803fa3f3cc058cb3b3e055c2481300e54a02381101dd0a00670fd21204bc52cef08fe150e681538461b00a702296c02b08c09e012e02ae4092492249007c0d6a3004366a8e00a732aa1080f49f212408f4c696011fa88ce6
private def patch111 := 0x3b563a67817db4873412481b95e05c6686cb0ad52816e021f8e173c22a9a14dc081a1ba1e00017c2ac810f13dc100599f803c082e9ad2803c85cc85821a80a77411885d2dc08a44b182011607790023e9250701054ac3ca05cc5fac104772283d04983cf5240461b5c4006e8cb49a11947b22081fda56548096dd698813d2ead4b00f17b06085309bfb2c05d9e7940015c7e2eb035f1494184ff3ab4680c957c3721012f682e033864e8902109615e426c5ce2b016460de9400d275ea5854c37f16c091ca0d96189a24045017c736a306149833bc0f952e8f60354a0e9101546052480422fc9640ae9a921208545d0d401b67327e86051a14d408cd923c60756a28ff099b7366e81d892d7f00b9cfa4c2030ae905d0bf9246c58485907b940fb80cb6407548898f03a91ab038053ba432c0a6daa95a0184ea4500382482d304913a121c30b4159440324e5c1f034a2e51c800e39b3d028d9b988e038a76aab0a634373a01fe0425b02cf97384a17fa57d020af162e2f85e314d6782da4d83ea079a4b593008c71a69012b033a9808e9793b406cc9b5570c0e1d824010533f584005dc708c14e2cc11a03e7280940c06b8c0480fa859a820200b622c01ad3335201772f930c46306f5761342d1d630371228f9813787ea380fd09585817ea110d6090d1db5c0546ae95c00d7c123fe0056d554d03c937419812db085500c115ca2007a44bcf301c569e3801ad26f23400301e566049caa9cb0383348af89d41963dc0d692818615ecaccc3003a28d4e80e103aa3802e0a4d2802205be8a080b6807a007caaa8140eec8c08e16fe77cba039a0d2a700283481d80e28df942065e691ab0939572f3059f8077542b448343e009c9d62913b421e1b059a1f957c0575941de01f0cd87500e06625f045e3244442e849903e06e456d3b1a4851cd200f01429800e58571f8125ec6ccd0381156900092af456c079135bb810e420e7e0b104606d804bb2107c2b651da8e119210e77005b1c339813585e8b00bec073a816aa4d12c02710b312841bb1611c0ad9381dc07061d0210315108d500348089b02df825834151e699d903363aa0781bd8110b02cc4bb24a1334ba475004a488ff05a896725c0cf44caa2008212a6400336061404073002042b512485e0302aa56d023619b0e00c71f58104ac882ba015a08490d02404a8b6819b96135c01f542362056077176028f49a84819918323005156e96613dcadc9901d40b918811da981cc0a3d0c2a6028295dc000975aa7e808bae113007e54127c024221647031237e23843cadc360012cf24241028b192a095752cb180a713e8ac0d1c490b016823943802f216cba80882cf02803996515a25e42c163092f09f1a84f029b25003a95b9f2133859607033602a2784258908dc04c15a948112aa812c02264b86e018c901184205d589b0063c2c46f0a832cac3044fa635f4253cec3b0162241438030809878018d80d2100c3c0b990048e8790c014b3f4dd058080638c0c187c072018e805c3092702d0b80df9337a025e139a16060c37433025c176da003929b36c02e0b1c0006180884c018f4d27e00322a212402dc454260278a482901954949a815d99f22003884441c131e2bdf50a4f43e0a80e52493e008e8ff21014888840309d44708600eda4e2d00b1418a4a13129cc4f0a833268d017603729004cd4081e028a8856d01a74b65401052370040b7c6d0c205366847b09144b486808ba0a5fc0341152ce05345bcdd025c264b2815d93f22007c0d3af0028e97cc800154989b042b28002c2a94b810805001e15c01324b66f807413c7780b44028c6020a9a879022e3f23780cfa422184ac4641ac152c57ca302cc0681004ef9935d02371328f6006e4a1d902083a6880088a5d0700b042e07c04927208c02732ba72015d8680900a70101ec04e262087009c4b833804ea1153404c8f5abe04467944502b204639815682826c07c4fb17405424143701e14103b885206a76805e46a36e026486d070236054b280a79e6528006d1d1da04bc5c4bb01ba42c2188a587470829f40b20a134a70142028b1b4588087a4104c0069260b4013c369c9002b46a6e811f9a410c0a5825122148644123
private def patch115 := 0x116076b541750ca84b04663b84c004c83cca807d1f01140404a3ebe00d61b19301dd31117410294823004faf008f0b736767b04c8bba674121c65812021cf6d4503a25d2b1817b8a4b3806ddc9bb208de23d31044d406460851310a203134fe91a05d6486c80c8207e0481b9a3090c063511dc6045eebd310424374c8823d0ad15c11f01683c16e2c215401ef4416a02259405644e0970afa0200f884b00c61af8980733d93800eb843caa044aee0a002ad72609822c0084e86531ec08e02e4f151a0a041717c0177b4b5a42b0d8d3d61738bec3c03fe012fc00e3bbe3a80db96135e045a8fab20c393ce170062ba26500fd0ed322008af2cac01de3136f016eb5046408052c540188a50c9e01ea2d36d0057090bec0315ce2e216e4bcc7a03136761c815fb5f1c403b19a438084e65c11043f18e2881f68f26dc01d9db0c2153ed0554021d7160d81c829c47c005529d5805ee48e8403645a08801f31ec50805ec23dc2176e9352b01607403a045aba82680dc43e47206da20e3b041c2ba2f01b112a8cc0b48d24e416da1423602a36925c01b42be37c2005d08640058e8416098d5ef0f05429b9a0c01b9c4a500358e04d6085771a858096b237cc0e904bbd408084b0e803a14d83181ef1ee0000f380a34c07785a5960bb82e4c7005c17faf02c2555304034cd1d6c0b643bee480c9b7322410143115a0582b1d9c00747082e01baa841180ee85433e044a38a9d0b844a46280bab3760c08b99029206625420d02331f94581f90590f00d00cebc0073c0a1a001ed3d73381410399bc05d1aa01a125cd15170b2a51a5701582bd540087d3141e15767360f016563ea601752894d004394fc1a074c45911017b41d2800ff8f79c40a8cbbc4810c8c99340358444288199258130079829cee059ca113c01a555ee7812da357c000e97c31403f2b814b0ba103a52050b22480005c8804dc1256c687b03851ec6a0181a4f2900d9cada12058a1be0703421b2c381c50e90940334f1c8607143202703772645200a5309294065580018005cc586f03071c6dc81ad01d51c0e1c06880070a1fc0f016f6001881a11cd0f406257c0e0048cafc73019050eda014fa8c0a407b56024611a2c280301b73df08853b81e8542d48aa1ba15d439dbf01d65a46f80c42ce4c40d24cb0e814f2561f702445545f801ba577c42cfcd405606a2540b4033d34c2e015b05c7a000797d16c132ab9848091746cfc00c7ae32100b891a872232cabd5512b1466930034a926bc03e4224ac05049e46f01365cc2381ae0991580ce4a419005ba86c8310c05d806049ea2a79c0d2c7f84801140d64f01d05408b002d2e809c0d3c5b822261e3b14f02e03829401951711c424908bc7205307c560006d5c61d81958274840a0d2d8f20684034bd081d474ec80422d43242c2c66a9805ba44d7f00c31e51c81510eb6e00ac858b56064a440890165404e8811c2125ac0a8cb13060444815810a19422bb80a5a9246808fd251d000fa2322b031e02c3e01880733500b648926e05d861c200a2246c8f850d15e718015948228016a59e0308e24acb1010ea3b2cc045cf137611de9116a02e916068803b1ad7782161429ea01fea30aa19a14c470055799133402514d002040e91490125d41e2b01628c747c064d3784201764c1f3008f4f86d808197e7602669300f603ea8dc8c0a781a8b2806903e7f006652f00005a4340a00a723a039806227f06028190f1781582004fb08b14ea4e890813964803006b3dc01be9cc190a78028ae802a94f76c07b4d9ac620145f5cd02632ec8f014a0e447c048cc4b7004747a49902852648580bc251000267d171be03c27e90e00074c06681290685c4230931942022054dc600132fee0813c90249408882931c14ec0a542019b15ae0015e80c0fc474d0f02e03a01f9ad013a4943681550e9068267ce3aac05224f4180131214e000619f2564002406bb004b04f10108614189e00b622b20003b12305e051a3e858093d3b4a68040a034f000512489c251c1c0b4
private def patch119 := 0x549bc42181220b48dc186a9ec2d048b2a821811d3d33ac23e593d12077a9460c02043398182221da5c002e9b9c76080e54a10015325b8e01f8ab247809cddc9e807166867108785256a80043f8038013dfa8760384f802103cc5d80988028d5c780725dcad608c867c460c094a2a702328845080f8d6113008e41ecca041b242e88178968ad011787ea3800fef215b0157792928185b6432429a8175d208a26e01300d37aa7184daba0610664de61040336f2c8004690f24581e8a4468c091171ca805de4e6ad03db53a5e00f18acbd8311cad9f6045eaea7204621340b0d0ab7b6580af1a82c80756b407802c16e82d0007baf58001557acda05d2bd5d1084578666812f3910040fa8773b016cabf49004213aa1c80123b245011184e948108032ef701ee7345b854c2239e406b96bcac0416bd627031358ce0004b31d8b409b5b816017f83a993018e5912e01e22045b80941b9920036edf934229163cc900172d89684735c61001422c51e403f5148c1807f067b8002f9c4a74003ee392c04291021e00b139713410746c97807da26d8800013d35d81cf2812102d15700c20490d902c12db46d1581b79ca7a42e18b9bda071c8059a00067244f005f38d3082c9d7585605fc8421e0b891b2fc0171a5580c02e9bda0e05aec543f0b914cc4e820701d0fc0f78e28de0370cf18002695a8e8858e02991c01b546cc205a842e6400dd7040006028570942279404c6057c956030bbd3669285eb8015400235b9990055ec4c000231630ae057bae311c0d3d38a32055e5b25602564112501412ca67807a909cc403fed201f031655c5a80b42d47d40e74f893e2568995d50bb13267488992149b805ac43d4027b223016007e5f2e6844135c06c00f9ad800064ca342409b146d2181d80a04c803c95bc0803ea56a7100a66a02301dd10b2fc086456ce80550acd3a0aad45aeb051298095408f97f19a0718678df0355382ad81bd9b93d006fc21d0003c8bc5580b4145e72041e31559001f9a086243b6c5490008c6683c019ba350cc07dd820da145a00a570ba213005005726d83c0cbc9934006da17559039c13c01012e0728fc4e6809902072e0c8a60b573b6298147ab51ec28e896c7417300305901e95c88101bd86c4580c711886006cc5c4df038e0fa3904ed1778f80cccfc8e800723aa6f00b1548e1048ab0f0e80d9c28a52048c985970113215320079b082b00afd3a8b603f0b784e00c93b51a80d6ae72a007ed5ba40140cb4c0d021d31b08858a1ca45008ad5a99804b6a60e402420a91301b08bd3740cf488a66019089a09028449ca384ad2e633808350aba806d21609c000f0af30006caf911c49651cb0806381c97300d05ba860548a375044b90e528400ec5be3e035a00e4d807d8249440580f24140326b545b0a3f3eadc054017b72c0c04f680a069248846122311f0c013c27616c0b5d108c203e4ad82c09235967b81a705d20c0d041f17c05482c9c5007501523808fa546dc2aed118f6166a2dcd41a513fec305129107ec00016a14625d07588909054eec280e129041c2bace58ce014a9e98500fd2631385661145d400c514b9e035e1921900be0991a014495965c04995b12005be6d08200472651000c1a84468249d5419c030aa903f22294a47380d1a625200c049698a02bc0aa1d015d1b10b808dab20982ba43c27c15da14931023c4924901741722200b8cc088235582817a0b0f0a63781400ec6580af8e103c01b29e137029c36884010a9f45840c20148dc02fa1a204015e4f479817095a1d00a6c70ae200bca903802bf1e29c814a9e50544bf05884a14b684c7b01e64ba1485651781882b948985a00a8a38a202ea16210015f97106408b8c6ae6021c8e559014504cfc017181e29009050905c15845701709fa47a1e80c0a493fc254d2920400e611a0001cc382c000fca3500405dd052c2006e8557f026c2f09100e490d6f4064911a5204405298109e21fcda054618d2a4289cdfa58047478cd302cf17406009e0287a0001d3c81a02a2195e101774945c80968f176c05e92908405505244e0148336d401640691f002e8a1ba605703289c026032a6f010e9fd0e424a51523c00ee950d70259072af802d12774c078492b22040a8040701f94100c80a711e6f409f0b90d8143e66d1b00794329d810697352003c462ba212b07f13302442d885009722c3984a904b0ec01e692c0000c24963a0064a35390007d2889205224303e1a5632616854e8c01142a00199de14c65c0340a081feb280ab9f847409948c1ce14da53c6d
private def patch123 := 0x121cf7184040e16f1581523c10500316010780152fdd05110d5476700fa2c6a8c0439b7c6606085aab908f57d45085f9ab120c254df281a072299a0410516f50c022d1005380addce02a14e6eb8a4016f7c00781943504700ff54d862086889c1224651cc75048c3618842209f107017860364103752fb300145b7d4e00ee948ace183a8250103fb058f581a2b124f4213019e12014cc1a6903750193500a43c42f80b85a72641112ea5740bc24a0c689e527151407ddd611618b2164550a7e18b6680d63b8078109877ad207d49a447003e6b10001c7ab24f00c199f0f037c87259200e11af7a047a203b2c00edae3da17f63fda8005e44d6181c98828d41044be2842654b718e0408084ce0825174b9c05b9d19c608402194e09147640980212ed96c02b8b5dc60034cfe08040c060c006059d129c0214afdc20242bfe3d016f7443500942de95407c1b92860770641cc03e1208d70170014a380fd0f517a02b0e78511b3a0612d82080fe46c21d56d4a40078e902309ad4cd40020d0c13dc3044c080217a8429b0033c1492984e38cab2c2fdcc2a340002e6cb504241102e01e69426880899b418c0146e093a0bf42949b01352828d82121cd0860228e501b03191412c82090870980f540931a04b2bddb503fd1468086050be1600cc8ac44807e244cf501666b0a7040519aad00051bb9e405bab7d39037b3d8c904fbb2f5a04e093093e06cc93d3900c76ec0201d02171700d793a95c176e2456302116449101c10ae6ec0625aa84006d0895220aed596480135b023e82c1d5991c112ebedce0bce23247817c0428bc0ee03925a10eed30ee002d6809200b329585867d920c5a05fc92d8203bd2244a814dae014c0c41419581492be0e501da4431781732764bc2c59311b816c87d8a403982aa5901d60dc0d802897eafe0614091f0028d1791b80a9323200056576ae0011e0ea8800ef6580b8115a277f003f91646406422a5c803491e6c6851920a8102139941340158c451c137e1608e01012816e801114fbc421906865f036332465819599e5800b4d092fe03144066200363cf2284fa899944027475ce20368bf43c01c95ee3285252ca0700d20e90a8065075116107e60e7a019a0356300bcd1e19205f8555a600936007e05bd8f106c00817429406dc23cec031a40654054da8f0b80cdca828a04aaaa0c002544b8bc01a493f41428516502c13e0aa53f0ad1140eb00ddace3e82c84d322006be46898016d5dc19055388f7b806250c3f0057a7b16d097a5ca3301ac0853800c1c7030e03dab18640add41e7b080520984407755d9c80474795cd034b1787505ae83824404257583a0332b4c7d01af55895853727c2940c58d41ac13e23d222025950e4a8505aa03780a38abb9622f8b3caf00a45c263017d1ed104081531ad2109ab9c3002e0248c3015e1606602d006896e164c1f52b00bd4e6d2041a2d631004bc8146a00cca696608f4486e1818d1711b002596b83a06544f80c029847a380069a905b407994f8b20276b146802ba00ed400272c23a809e830ba400263fa3003320f42d89751c202004256189a061a5981402ce3a85601960171a82ca01e906065021c4401241a91104988c788002455f090015c74def02b13987e811322352840755e8d4163828c7500d05644780792306a008ec213b4020446215029715acc000c9038740679490a405dc2891a01534b6ae00f32761300651480541324a340e02702b8c0857012139c06554282005145a1540a0105cee018104a17425a12d25e0208a5c2202fe08001005aa3061c0a5c0cae002949294202ad35600816e8af36444a8543f6030c9bc0101c249a63803b99e748459d2f19205c00a0780a2243a1f047e8877d82b28149bc020a749a502d40824209678d301825e8ac37c04127991608a04c27180bd0c87540b146b8c200589b4a6005729aec084c0c87a40a70b08bc006c9bc05018d47e5481219dd1e00b04449103160669b6016e4667980e78026e805512984004740457f023b3c00980db22f014093c612ba04f2548d902423982b05079f302005a9151a6055e0f06a025c2ea6a00e9a121300775058c802ce8b0bf02a119e3e851783f5b807a8fc924017a489c300e23cab101011be3e40880292e602601c9c70a3f3622604578bb7380964999fa0156565b0001b49a0c00f99d2348258050b6e1102005d110e4392b7005092c6e407bcd0a40152e2c447
private def patch127 := 0x1547f048012d25bb100b69cf89407d884de6027472ebe014c34f7c00ea975aa803ecf605a0c7b0c07d019536b2d40f1d741aa1706c413c04820581101e89668c8003520dd20500ade780ad1698d8084fbea11001919e4b408e42b4be03ac3e10e0235855390052ded0f415c6b9a15040f4748501163b21940c553ec7808c03688d010979a63820d23016c111424296083c860420c2b2a4ae822612c3102881cd9f205ee58e9801ef75a1a00f23825e46e984b4680542de069044e1ce07005d3be3601084de9ce271eb743e01235594701e385983c2e5d103b405f427e9902ec0e14e01123902580b51aa850060ccd48f04293024a09ec1d663c1040ee10025a28ea5503c6182f88442985b782a9535c98067ac203b01b66dab982001d71e00cc98105a08082216a009674c10054cad27ac0711bf1de01c0846ae140c25c7d0457b854d80e3d4a0b226b641e3002e22df3586090b23f00304dc58202aede51b028f5dad6815eb1a3f00880cbd300636ba8af0bff2a6408147b391ac26a1bb84616c4aa02d02574ad2105be14d79c2f28c627a054c81a4008906d8950118b4a1d40a197eac40354b7dfd029063e5d09842af5040a797fa3c17504c98702e55d64001cca1734009f8be4cc01528b67b027f4751084422ef7e007d5a38c00126da89302376388b008c3405400e189bb4006b494cf901164f3220124b1a38c0a285c4d017c60882f0279548dd01343141c80c255792005ae9a1a5011552b13810a32b1f00d25271f8049ac5878093b08150817aaa14040cb0483fc073e7144400fc5f8d98173ab6048080147bd406449ec92039b3246401d715126c0f1059858027cc21790aeb52e7480273451540eb45f1cc06908590a00153ff300049b3a2c40cdd1699a06e86350a03254925a8509afe0e028b95031406ee4d10d030f4aa1201c10d44300dec4826010fc49676003b4fcff00ff12d93407057a1e61166b35a0006f0c33e00edaf820c260d7ba1220e8a99d00b920623d81482166dc6be4ff2a60186c640c11376200d005c2ff440254d7d9c20606860fc02b75081780c52f90382219870b03408b5883034729c8b01a114346c0db4728d606c447c8c026a18f0684a42ab5ec0c04cea96115ebd86b02055724e85b301b04805e96d9620492a50c2034b0827e000f0e993c01bd62a88033e1e23b002639510847891b9082b19190a400dcab5640ad507ed604e4a755b802617301e05bc3b594032c11a9100092e60300c84c60ac027eb08f6010359070817a8385d429e12e02a161e5c0cf021850a5700cd02f8902c58b208a014a8e9c3030626a7f8153a023580b68602d4064e2e851003f4e0c00013ac404828a03dbd813b281d9c00325567e017e1770582844b23a812d40e61d0b0c27a1e0141946660260098c1004f0035be00005685e81232550dc05380ac34055a1e58502ac23cb5057e8c23a804890db5806280f44a02764303a84afa8736426d108b0604a6435ad0a093c6be05561cc118003c39c3014d64998d014831ef000f29727000580cd3aa052e4ad5802673f464816d13629c234549126052274494126c3f0518045a853640ba83416010b62b20818a451c4000931c26f80af4bb0f403a09605e09052a0f4810d1236a82a04ed8382248799a60aa33463880cd26226c0695249ea05d60c41c01a13b2c2011681469c02f13f00202b8229e8004a5002a053f0c756421f902318046e82044016244e9d81249cb3c02030fe31c00da585d902d20c8430042a780f44a04c897c21d49c82302533ba42854297b35c28bc3b32e030c9542300a14e817815d8fb26009aca426201867a98f008741aba0113a040ec207524a40050c4811600ed4d21a00b4a2e43002793197002d2425c90ac808009805e0647a00a40b7874058a1042108073aacb01231d112407690f86202aa8e8cc004e3c2c185359304482109201fc054423ccc00cb4a848805c20d53023690c26a01c095004093c28cd801488dd33007750390004644594509d53fe49005b20c4d820a92705e04e256449089f056e8892a18819c099474a0a128e8cc21

private def residues : List ℕ := [3, 7, 11, 15, 19, 23, 27, 31, 35, 39, 43, 47, 51, 55, 59, 63, 67, 71, 75, 79, 83, 87, 91, 95, 99, 103, 107, 111, 115, 119, 123, 127]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem complete : ∀ r ∈ residues, goal r := by
  simp only [residues, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨of_checked rows3 patch3 (by unfold checked; decide +kernel),
    of_checked rows7 patch7 (by unfold checked; decide +kernel),
    of_checked rows11 patch11 (by unfold checked; decide +kernel),
    of_checked rows15 patch15 (by unfold checked; decide +kernel),
    of_checked rows19 patch19 (by unfold checked; decide +kernel),
    of_checked rows23 patch23 (by unfold checked; decide +kernel),
    of_checked rows27 patch27 (by unfold checked; decide +kernel),
    of_checked rows31 patch31 (by unfold checked; decide +kernel),
    of_checked rows35 patch35 (by unfold checked; decide +kernel),
    of_checked rows39 patch39 (by unfold checked; decide +kernel),
    of_checked rows43 patch43 (by unfold checked; decide +kernel),
    of_checked rows47 patch47 (by unfold checked; decide +kernel),
    of_checked rows51 patch51 (by unfold checked; decide +kernel),
    of_checked rows55 patch55 (by unfold checked; decide +kernel),
    of_checked rows59 patch59 (by unfold checked; decide +kernel),
    of_checked rows63 patch63 (by unfold checked; decide +kernel),
    of_checked rows67 patch67 (by unfold checked; decide +kernel),
    of_checked rows71 patch71 (by unfold checked; decide +kernel),
    of_checked rows75 patch75 (by unfold checked; decide +kernel),
    of_checked rows79 patch79 (by unfold checked; decide +kernel),
    of_checked rows83 patch83 (by unfold checked; decide +kernel),
    of_checked rows87 patch87 (by unfold checked; decide +kernel),
    of_checked rows91 patch91 (by unfold checked; decide +kernel),
    of_checked rows95 patch95 (by unfold checked; decide +kernel),
    of_checked rows99 patch99 (by unfold checked; decide +kernel),
    of_checked rows103 patch103 (by unfold checked; decide +kernel),
    of_checked rows107 patch107 (by unfold checked; decide +kernel),
    of_checked rows111 patch111 (by unfold checked; decide +kernel),
    of_checked rows115 patch115 (by unfold checked; decide +kernel),
    of_checked rows119 patch119 (by unfold checked; decide +kernel),
    of_checked rows123 patch123 (by unfold checked; decide +kernel),
    of_checked rows127 patch127 (by unfold checked; decide +kernel)⟩

private theorem cover (n : ℕ) (lo : 100000000 < n) (hi : n ≤ 550000000)
    (hr : n % 4 = 3) : represented n := by
  have hl : (List.range 32).map (fun j => 4*j+3) = residues := by decide
  have hm : n % 128 ∈ residues := by
    rw [← hl]
    exact List.mem_map.mpr ⟨n%128/4, List.mem_range.mpr (by omega), by omega⟩
  exact complete _ hm n lo hi hr rfl

end CubeStrips

theorem omaChildProof0 : OMA.R_oeis_a343411_R1_H2_R1_H1_R1_H4_R1.H1 := by
  intro n lo hi _ hr
  exact CubeStrips.cover n lo hi hr

end

section

/-!
For each residue r modulo 128 with r % 4 = 3 the bit numbered b certifies the value
1000000000 + r - 128b. Combine the two floor terms first, shifting the longer
row by each member of the shorter one. Use row pairs with at least one group of
size 25 or larger. For x divisible by four we use the larger selection
with threshold 10, since each such pair is reused more often.
Then add even cubes and powers of two
with exponent at least seven. The final 29847 tuples are packed in 37-bit
fields. A kernel check for each residue covers 3515626 consecutive quotients,
including the boundary on either side if the residue extends past the interval.

Source: https://oeis.org/A343411 (Zhi-Wei Sun, numerical verification by Giovanni Resta).
The checker is adapted from @para1lel's proof for residue 1 modulo 4, building on
the reversed bitsets of @Ho2ru and @teeverc and the packed tuples of @sunidhiashtekar.
Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a343411.R1.H2.R1.H1.R1.H2.lean
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/181335 (via LTS Wiki)
-- Credit: @para1lel (original verifier), @Falcury (adaptation and new tables)
-/

namespace CubeStripsFinal

private def collect (f : ℕ → ℕ) (base : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k+1, p => if p = 0 then 0 else f (p % base) ||| collect f base k (p / base)

private theorem collect_sound {f : ℕ → ℕ} {base k p b : ℕ}
    (h : (collect f base k p).testBit b = true) : ∃ j, (f j).testBit b = true := by
  induction k generalizing p with
  | zero => simp [collect] at h
  | succ k ih =>
    rw [collect] at h
    split at h
    · simp at h
    · rw [Nat.testBit_or, Bool.or_eq_true] at h
      exact h.elim (fun hv => ⟨_, hv⟩) ih

/-- With entries in increasing order the two subtrees have short bitsets.
The bound at each leaf is checked, so the order itself need not be trusted. -/
private def tree (f : ℕ → ℕ) (width r : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, top, p =>
    let v := f (p % (1 <<< width))
    if v % 128 = r ∧ v / 128 ≤ top then 1 <<< (top - v / 128) else 0
  | d+1, top, p =>
    let len := width <<< d
    let v := f ((p >>> (len-width)) % (1 <<< width))
    let mid := min top (if p >>> len = 0 then top else v / 128)
    let left := tree f width r d mid (p % (1 <<< len))
    let right := p >>> len
    (left <<< (top-mid)) ||| (if right = 0 then 0 else tree f width r d top right)

private theorem tree_sound {f : ℕ → ℕ} {width r d top p b : ℕ}
    (h : (tree f width r d top p).testBit b = true) :
    ∃ i, f i + 128*b = 128*top + r := by
  induction d generalizing top p b with
  | zero =>
    rw [tree] at h
    split at h
    · rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] at h
      have := Nat.testBit_one_eq_true_iff_self_eq_zero.mp h.2
      exact ⟨p % (1 <<< width), by omega⟩
    · simp at h
  | succ d ih =>
    rw [tree] at h
    rw [Nat.testBit_or, Bool.or_eq_true] at h
    rcases h with hl | hr
    · rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] at hl
      obtain ⟨i, hi⟩ := ih hl.2
      exact ⟨i, by omega⟩
    · split at hr
      · simp at hr
      · exact ih hr

private def Y (i : ℕ) : ℕ := (i+1)^3 / 2
private def Z (i : ℕ) : ℕ := (i+1)^3 / 3
private def X (i : ℕ) : ℕ := (i+1)^3

private structure Row (f : ℕ → ℕ) where
  rem : ℕ
  bits : ℕ
  sound : ∀ b, bits.testBit b = true → ∃ j, f j + 128*b = 1000000000 + rem

private def mkRow (f : ℕ → ℕ) (r p : ℕ) : Row f where
  rem := r
  bits := tree f 11 r 8 7812500 p
  sound := by
    intro b h
    exact tree_sound h

private def moved (word s r v : ℕ) : ℕ :=
  if (v+s) % 128 = r then word >>> ((v+s) / 128) else 0

private theorem moved_sound {word s r v b : ℕ} (h : (moved word s r v).testBit b = true) :
    ∃ c, word.testBit c = true ∧ ∀ a, a + 128*c = 1000000000 + s →
      a + v + 128*b = 1000000000 + r := by
  unfold moved at h
  split at h
  · rw [Nat.testBit_shiftRight] at h
    exact ⟨_, h, by omega⟩
  · simp at h

private def joinRows {f : ℕ → ℕ} (g : ℕ → ℕ) (r : ℕ) (a : Row f) (p : ℕ) : ℕ :=
  collect (fun j => moved a.bits a.rem r (g j)) 2048 160 p

private theorem joinRows_sound {f g : ℕ → ℕ} {a : Row f} {r p b : ℕ}
    (h : (joinRows g r a p).testBit b = true) :
    ∃ i j, f i + g j + 128*b = 1000000000 + r := by
  obtain ⟨j, hj⟩ := collect_sound h
  obtain ⟨c, hc, add⟩ := moved_sound hj
  obtain ⟨i, hi⟩ := a.sound c hc
  exact ⟨i, j, add _ hi⟩


private def powers : ℕ := 0x5ab49ca307b9ac5a928398a418820
private def pairRep (a : ℕ) : Prop := ∃ y z, Y y + Z z = a
private def sumRep (a : ℕ) : Prop := ∃ x y z, X x + Y y + Z z = a

private structure Strip (P : ℕ → Prop) (r : ℕ) where
  bits : ℕ
  sound : ∀ b, bits.testBit b = true → ∃ a, P a ∧ a + 128*b = 1000000000 + r

private def fromY (r : ℕ) (row : Row Y) (p : ℕ) : Strip pairRep r where
  bits := joinRows Z r row p
  sound := by
    intro b h
    obtain ⟨y,z,hv⟩ := joinRows_sound h
    exact ⟨_, ⟨y,z,rfl⟩, hv⟩

private def fromZ (r : ℕ) (row : Row Z) (p : ℕ) : Strip pairRep r where
  bits := joinRows Y r row p
  sound := by
    intro b h
    obtain ⟨z,y,hv⟩ := joinRows_sound h
    rw [Nat.add_comm (Z z)] at hv
    exact ⟨_, ⟨y,z,rfl⟩, hv⟩

private def gather {P : ℕ → Prop} {r : ℕ} : List (Strip P r) → ℕ
  | [] => 0
  | a::as => a.bits ||| gather as

private theorem gather_sound {P : ℕ → Prop} {r b : ℕ} {l : List (Strip P r)}
    (h : (gather l).testBit b = true) : ∃ v, P v ∧ v + 128*b = 1000000000 + r := by
  induction l with
  | nil => simp [gather] at h
  | cons a l ih =>
    rw [gather, Nat.testBit_or, Bool.or_eq_true] at h
    exact h.elim (a.sound _) ih

private def shiftX (r : ℕ) {s : ℕ} (pairs : List (Strip pairRep s)) (p : ℕ) : Strip sumRep r where
  bits := collect (fun i => moved (gather pairs) s r (X i)) 2048 125 p
  sound := by
    intro b h
    obtain ⟨i,hi⟩ := collect_sound h
    obtain ⟨c,hc,add⟩ := moved_sound hi
    obtain ⟨a,⟨y,z,ha⟩,hv⟩ := gather_sound hc
    have hsum := add a hv
    refine ⟨X i + Y y + Z z, ⟨i,y,z,rfl⟩, ?_⟩
    omega

private def regular {r : ℕ} (rows : List (Strip sumRep r)) : ℕ :=
  collect (fun w => gather rows >>> (2^w)) 32 23 powers

private def represented (n : ℕ) : Prop :=
  ∃ x y z w : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x^3 + y^3/2 + z^3/3 + 2^w = n

private theorem regular_sound {r b n : ℕ} {rows : List (Strip sumRep r)}
    (he : n + 128*b = 1000000000 + r) (h : (regular rows).testBit b = true) : represented n := by
  obtain ⟨w, hw⟩ := collect_sound h
  rw [Nat.testBit_shiftRight] at hw
  obtain ⟨a,⟨x,y,z,ha⟩,hsum⟩ := gather_sound hw
  refine ⟨x+1,y+1,z+1,w+7, Nat.succ_pos _, Nat.succ_pos _, Nat.succ_pos _, ?_⟩
  change X x + Y y + Z z + 2^(w+7) = n
  rw [pow_add, show (2:ℕ)^7 = 128 by decide]
  omega

private def extra (v : ℕ) : ℕ :=
  X (v%1024) + Y (v/1024%2048) + Z (v/2097152%2048) + 2^(v/4294967296)

private def checked {r : ℕ} (rows : List (Strip sumRep r)) (p : ℕ) : Prop :=
  let patches := tree extra 37 r 11 7812500 p
  let mask := 2^3515626 - 1
  (regular rows ||| patches) &&& mask = mask

private def goal (r : ℕ) : Prop := ∀ n : ℕ, 550000000 < n → n ≤ 1000000000 →
    n % 4 = 3 → n % 128 = r → represented n

private theorem of_checked {r : ℕ} (rows : List (Strip sumRep r)) (p : ℕ)
    (h : checked rows p) : goal r := by
  intro n lo hi hpos hr
  let b := 7812500 - n/128
  have he : n + 128*b = 1000000000 + r := by dsimp [b]; omega
  have hb : b < 3515626 := by unfold b; omega
  have hm : ((2^3515626-1 : ℕ).testBit b) = true := by
    rw [Nat.testBit_two_pow_sub_one, decide_eq_true_eq]; exact hb
  unfold checked at h
  have hbit := congrArg (fun w : ℕ => w.testBit b) h
  rw [Nat.testBit_and, hm, Bool.and_true, Nat.testBit_or, Bool.or_eq_true] at hbit
  rcases hbit with hit | hit
  · exact regular_sound he hit
  · obtain ⟨j, hval⟩ := tree_sound hit
    change extra j + 128*b = 1000000000 + r at hval
    exact ⟨j%1024+1, j/1024%2048+1, j/2097152%2048+1, j/4294967296,
      Nat.succ_pos _, Nat.succ_pos _, Nat.succ_pos _, Nat.add_right_cancel (hval.trans he.symm)⟩

private def rowY0 := mkRow Y 0 0x273cdf9af33e63cbf96f2be53c9f92f23e43c7f8ef1be33c5f8af13e23c3f86f0be13c1f82f03e03c007fefddf7be77bef5de7bc777eeddd7ba773ee5dc7b876fedddb7b676bed5da7b4767ecdd97b2763ec5d87b07600bfd7baef5ceb7d6bacf58eafd5baaf54ea7d4ba8f50e9fd3ba6f4ce97d2ba4f48e8fd1ba2f44e87d0ba0f40e800ff9f73de79cef9d739e71cdf9b735e69ccf99731e61cbf9772de59caf95729e51c9f93725e49c8f91721e41c800ff1ee3bc738df1ae33c638bf16e2bc5389f12e23c4387f0ee1bc3385f0ae13c2383f06e0bc1381f02e03c03800
private def z3 := 0xa31349cc3524307484c052
private def rowZ0 := mkRow Z 0 0xb3f61eb7d57a7f49e87cf79bf31e57c979011fe33c4f86f07e03bef7aeefdd3b8f6eed7da3b2f62ec017fae759eadd4fa874de95d1fa2741e7dcef9c735e65cc017f2ce53c9b91f20e3bc6b8bf14e23c3b85f08e0bc0b800
private def y3 := 0x49672ca58cb096
private def rowY4 := mkRow Y 4 0x4c19031060c401782e05a0b18602b0540a41430804e0981282460808c11021040c001
private def z127 := 0x16123f4045fca10bf104
private def rowZ106 := mkRow Z 106 0x166ec1d6baa74ee91d0b9e736e61cab9271ee31c4b87d0ce0dc037d6f4dddba3716dcdadb43656c4d7dae3596af959a9b5069ad29a3b44682cf99db3866acc997b2c652c9f13323640c758d317628c458730b610c15813
private def y25 := 0x40a6148288500a
private def rowY32 := mkRow Y 32 0x9c734e61cc096728e49c838e718e29c4386708e09c037e6f8de9bc3780ecdd1b93706dcdb1b53686ccd91b13606bcd71ad3586b0159aa3526a0d39a634a690d19a2342680cf99e33a670ce01b334664cc19732c654ca193324644c818f31c634c618c016628c498830e618c2984306608c09803
private def z99 := 0xaf14c9fc3b24f08c87c0b2
private def rowY44 := mkRow Y 44 0x4e594b22232c257cae95c436564ab9552a884ca894f29a5310594928e514a22032825
private def z87 := 0x9b9259ae3163b86582e016
private def rowZ85 := mkRow Z 85 0xb2f602bfd7eacf53e9bd1fa0f3be6bcbf94f23e3bc5f88f0be0bc007feff9f3bcf76ee7dc3b6f6aecfd93b0f5eeb7d63aaf52ea013fa7e4ce93d1ba1f40e7bceb9bf34e63cbb95f28e4bc8b9001fe3f8738cf16e27c4386f0ae0fc1380f
private def y46 := 0x4a4748a90d20a4
private def rowY52 := mkRow Y 52 0x4e99531a61c4297d2ea5b4b38652ba554a694708a4f49a92d24e0948e91521a41c029
private def z79 := 0x1552273d459c950a70d4
private def rowY60 := mkRow Y 60 0x4e89bb2762ec1d7d0f75ceb5d63aba16ea9d4ba874f41dd33a5748e8e81ba2742e81d
private def z71 := 0x161a26406598a18a6106
private def rowZ64 := mkRow Z 64 0xb275eeb1d4ba814ce8dd039d734e5dca39171ce2dc4385704dfdbe3796f01d9b9b706dada9b3b646c2d79adb586aad49a7b4c692d2023343680cf59d337668cc59732b650c959131f638c658c016626c4186b0a60ec1180b
private def y67 := 0x41662c8588b016
private def rowY68 := mkRow Y 68 0x4e194326230c217c2e85cc361642b8550a984c2884f09a1330584908e114226030821
private def z63 := 0xa7d311df34447c7105f044
private def rowY76 := mkRow Y 76 0x4d592b156244157aae55aab4862ab554aa55490854ea9952aa5208a8d512a15424015
private def z55 := 0xa793d9de3764787d85e076
private def rowZ42 := mkRow Z 42 0xb1f5deafd47a5f45e7fcfe9cf33e5bc9f90f1be2bc3f84f03dfbbdf78eebdcbb7f6fcd9da7b3763ec1d77ad757ea9d47a774be91d17a173fe7f8f39cf36e67cc396f2ae4fc9390f1ee37c638af12e1fc3f06709e0dc0f807
private def y89 := 0x48a714a28c508a
private def rowY92 := mkRow Y 92 0x4cd95123626c0d79aea1c6b4d61ab355428d49a834e69a831a534868cd1502342680d
private def z39 := 0x12b23332c5cc6b0b302c
private def rowY96 := mkRow Y 96 0x136e65cbb95726e45c7b8d716e25c408770ae0dc0b7f6fadedbcb776eadcdb8b6f6dadadb4b680ced95b1b616bed75adb596aed55a9b5169ed35a5b4969011da2b43682cfd9eb3b672cdd9ab33662cbd96b2b652ca013b25646c858fb1d636c658bb15626c4587b0d616c258400760ac0d80b
private def z35 := 0x12e2393385e46e0b9038
private def rowY100 := mkRow Y 100 0x4d192316228c117a2e45ac351622b4548a584a2844e89912b0544888d112216028811
private def z31 := 0xb3d4920f3a453c8908f0a4
private def rowY108 := mkRow Y 108 0x4c590b1160440578ae15a2b0860ab1542a45410814e298528a420828c510a11404005
private def z23 := 0xb3955a0e3d65389588e0d6
private def rowZ21 := mkRow Z 21 0xb175ceadd43a5744e7dce39973025f4b393720e35c5387708e05bf37b6f0dd5b936f6d8da5b4067cccd8db035d6b4d5daa35169cd2da4345684cfd9e3396700df1b333660cb595327648c858f31b630c558930f618c2584007c0cc0d803
private def y110 := 0x42464889092024
private def rowY116 := mkRow Y 116 0x4c997122624c09792ee1c4b49612b255c289492824e49b8312524848c917022424809
private def z15 := 0xa1d251c731441c65047014
private def pairs3_0 := ([
    fromY 3 rowY0 z3,
    fromZ 3 rowZ0 y3,
    fromY 3 rowY4 z127,
    fromZ 3 rowZ106 y25,
    fromY 3 rowY32 z99,
    fromY 3 rowY44 z87,
    fromZ 3 rowZ85 y46,
    fromY 3 rowY52 z79,
    fromY 3 rowY60 z71,
    fromZ 3 rowZ64 y67,
    fromY 3 rowY68 z63,
    fromY 3 rowY76 z55,
    fromZ 3 rowZ42 y89,
    fromY 3 rowY92 z39,
    fromY 3 rowY96 z35,
    fromY 3 rowY100 z31,
    fromY 3 rowY108 z23,
    fromZ 3 rowZ21 y110,
    fromY 3 rowY116 z15] : List (Strip pairRep 3))
private def z7 := 0xa19319c634641871846046
private def y7 := 0x4ae75cab8d70ae
private def y29 := 0x4626c4988b1062
private def z103 := 0xad9499f63a64d8898760a6
private def z91 := 0x14c2153b05548c0950b0
private def y50 := 0x47c6f89f0be07c
private def z83 := 0x9d1289b43223d068834022
private def z75 := 0xa35281cd3204346804d020
private def z67 := 0x164a2c4125b0a48ac112
private def y71 := 0x42e65c8b89702e
private def z59 := 0xb2122a0830a5206288800a
private def z43 := 0xaf5401fd3804f48007d080
private def y93 := 0x4e27c4b88f10e2
private def z27 := 0x13aa3836a5e07a8b806a
private def y114 := 0x7f8bf0fe0fc
private def z19 := 0x158a143e2550988940e2
private def pairs7_0 := ([
    fromY 7 rowY0 z7,
    fromY 7 rowY4 z3,
    fromZ 7 rowZ0 y7,
    fromZ 7 rowZ106 y29,
    fromY 7 rowY32 z103,
    fromY 7 rowY44 z91,
    fromZ 7 rowZ85 y50,
    fromY 7 rowY52 z83,
    fromY 7 rowY60 z75,
    fromY 7 rowY68 z67,
    fromZ 7 rowZ64 y71,
    fromY 7 rowY76 z59,
    fromY 7 rowY92 z43,
    fromZ 7 rowZ42 y93,
    fromY 7 rowY96 z39,
    fromY 7 rowY100 z35,
    fromY 7 rowY108 z27,
    fromZ 7 rowZ21 y114,
    fromY 7 rowY116 z19] : List (Strip pairRep 7))
private def z11 := 0x15822d3e05b4980ad0e0
private def y11 := 0x44668c918a3046
private def z107 := 0x12ea2033a5806e8a003a
private def y33 := 0x43a6748e89d03a
private def z95 := 0x137a3235e5c8778b205e
private def y54 := 0x4d47a8b50ea0d4
private def y75 := 0x4c678cb18e30c6
private def z47 := 0x12ba1a32e5686b89a02e
private def y97 := 0x4ba774ae8dd0ba
private def y118 := 0x4546a8950aa054
private def pairs11_0 := ([
    fromY 11 rowY0 z11,
    fromY 11 rowY4 z7,
    fromZ 11 rowZ0 y11,
    fromY 11 rowY32 z107,
    fromZ 11 rowZ106 y33,
    fromY 11 rowY44 z95,
    fromY 11 rowY52 z87,
    fromZ 11 rowZ85 y54,
    fromY 11 rowY60 z79,
    fromY 11 rowY68 z71,
    fromZ 11 rowZ64 y75,
    fromY 11 rowY76 z63,
    fromY 11 rowY92 z47,
    fromY 11 rowY96 z43,
    fromZ 11 rowZ42 y97,
    fromY 11 rowY100 z39,
    fromY 11 rowY108 z31,
    fromY 11 rowY116 z23,
    fromZ 11 rowZ21 y118] : List (Strip pairRep 11))
private def y15 := 0x45e6bc978af05e
private def z111 := 0xadd3d1f73744dc7d077074
private def y37 := 0x492724a48c9092
private def y58 := 0x4ac758ab0d60ac
private def y79 := 0x4de7bcb78ef0de
private def z51 := 0xa91409e438249080864082
private def y101 := 0x41262484889012
private def y122 := 0x42c6588b09602c
private def pairs15_0 := ([
    fromY 15 rowY0 z15,
    fromY 15 rowY4 z11,
    fromZ 15 rowZ0 y15,
    fromY 15 rowY32 z111,
    fromZ 15 rowZ106 y37,
    fromY 15 rowY44 z99,
    fromY 15 rowY52 z91,
    fromZ 15 rowZ85 y58,
    fromY 15 rowY60 z83,
    fromY 15 rowY68 z75,
    fromY 15 rowY76 z67,
    fromZ 15 rowZ64 y79,
    fromY 15 rowY92 z51,
    fromY 15 rowY96 z47,
    fromY 15 rowY100 z43,
    fromZ 15 rowZ42 y101,
    fromY 15 rowY108 z35,
    fromY 15 rowY116 z27,
    fromZ 15 rowZ21 y122] : List (Strip pairRep 15))
private def y19 := 0x7ecbd8fb0f6
private def z115 := 0x122221308584620a1008
private def y41 := 0x46a6d49a8b506a
private def y62 := 0x40460881082004
private def y83 := 0x4766ec9d8bb076
private def y105 := 0x4ea7d4ba8f50ea
private def y126 := 0x484708a10c2084
private def pairs19_0 := ([
    fromY 19 rowY0 z19,
    fromY 19 rowY4 z15,
    fromZ 19 rowZ0 y19,
    fromY 19 rowY32 z115,
    fromZ 19 rowZ106 y41,
    fromY 19 rowY44 z103,
    fromY 19 rowY52 z95,
    fromY 19 rowY60 z87,
    fromZ 19 rowZ85 y62,
    fromY 19 rowY68 z79,
    fromY 19 rowY76 z71,
    fromZ 19 rowZ64 y83,
    fromY 19 rowY92 z55,
    fromY 19 rowY96 z51,
    fromY 19 rowY100 z47,
    fromZ 19 rowZ42 y105,
    fromY 19 rowY108 z39,
    fromY 19 rowY116 z31,
    fromZ 19 rowZ21 y126] : List (Strip pairRep 19))
private def y2 := 0x45c6b8970ae05c
private def y23 := 0x40e61c8388700e
private def z119 := 0x23e4365f8ad8be136
private def y45 := 0x4c2784b08e10c2
private def y66 := 0x4dc7b8b70ee0dc
private def y87 := 0x48e71ca38c708e
private def y109 := 0x442684908a1042
private def pairs23_0 := ([
    fromY 23 rowY0 z23,
    fromZ 23 rowZ21 y2,
    fromY 23 rowY4 z19,
    fromZ 23 rowZ0 y23,
    fromY 23 rowY32 z119,
    fromY 23 rowY44 z107,
    fromZ 23 rowZ106 y45,
    fromY 23 rowY52 z99,
    fromY 23 rowY60 z91,
    fromZ 23 rowZ85 y66,
    fromY 23 rowY68 z83,
    fromY 23 rowY76 z75,
    fromZ 23 rowZ64 y87,
    fromY 23 rowY92 z59,
    fromY 23 rowY96 z55,
    fromY 23 rowY100 z51,
    fromY 23 rowY108 z43,
    fromZ 23 rowZ42 y109,
    fromY 23 rowY116 z35] : List (Strip pairRep 23))
private def y6 := 0x4b4768ad0da0b4
private def y27 := 0x4a674ca98d30a6
private def z123 := 0xa95341e535049474065050
private def y49 := 0x49a734a68cd09a
private def y70 := 0x4346688d09a034
private def y91 := 0x42664c89893026
private def y113 := 0x41a6348688d01a
private def pairs27_0 := ([
    fromY 27 rowY0 z27,
    fromY 27 rowY4 z23,
    fromZ 27 rowZ21 y6,
    fromZ 27 rowZ0 y27,
    fromY 27 rowY32 z123,
    fromY 27 rowY44 z111,
    fromZ 27 rowZ106 y49,
    fromY 27 rowY52 z103,
    fromY 27 rowY60 z95,
    fromY 27 rowY68 z87,
    fromZ 27 rowZ85 y70,
    fromY 27 rowY76 z79,
    fromZ 27 rowZ64 y91,
    fromY 27 rowY92 z63,
    fromY 27 rowY96 z59,
    fromY 27 rowY100 z55,
    fromY 27 rowY108 z47,
    fromZ 27 rowZ42 y113,
    fromY 27 rowY116 z39] : List (Strip pairRep 27))
private def y10 := 0x48c718a30c608c
private def y31 := 0x4be77caf8df0be
private def y53 := 0x7e4bc8f90f2
private def y74 := 0x40c6188308600c
private def y95 := 0x43e67c8f89f03e
private def y117 := 0x4726e49c8b9072
private def pairs31_0 := ([
    fromY 31 rowY0 z31,
    fromY 31 rowY4 z27,
    fromZ 31 rowZ21 y10,
    fromZ 31 rowZ0 y31,
    fromY 31 rowY32 z127,
    fromY 31 rowY44 z115,
    fromY 31 rowY52 z107,
    fromZ 31 rowZ106 y53,
    fromY 31 rowY60 z99,
    fromY 31 rowY68 z91,
    fromZ 31 rowZ85 y74,
    fromY 31 rowY76 z83,
    fromY 31 rowY92 z67,
    fromZ 31 rowZ64 y95,
    fromY 31 rowY96 z63,
    fromY 31 rowY100 z59,
    fromY 31 rowY108 z51,
    fromY 31 rowY116 z43,
    fromZ 31 rowZ42 y117] : List (Strip pairRep 31))
private def y14 := 0x4e47c8b90f20e4
private def y35 := 0x4566ac958ab056
private def y57 := 0x4ca794b28e50ca
private def y78 := 0x4646c8990b2064
private def y99 := 0x4d67acb58eb0d6
private def y121 := 0x44a694928a504a
private def pairs35_0 := ([
    fromY 35 rowY0 z35,
    fromY 35 rowY4 z31,
    fromZ 35 rowZ21 y14,
    fromY 35 rowY32 z3,
    fromZ 35 rowZ0 y35,
    fromY 35 rowY44 z119,
    fromY 35 rowY52 z111,
    fromZ 35 rowZ106 y57,
    fromY 35 rowY60 z103,
    fromY 35 rowY68 z95,
    fromY 35 rowY76 z87,
    fromZ 35 rowZ85 y78,
    fromY 35 rowY92 z71,
    fromY 35 rowY96 z67,
    fromZ 35 rowZ64 y99,
    fromY 35 rowY100 z63,
    fromY 35 rowY108 z55,
    fromY 35 rowY116 z47,
    fromZ 35 rowZ42 y121] : List (Strip pairRep 35))
private def y18 := 0x4bc778af0de0bc
private def y39 := 0x46e6dc9b8b706e
private def y61 := 0x42264488891022
private def y82 := 0x43c6788f09e03c
private def y103 := 0x7dcbb8f70ee
private def y125 := 0x4a2744a88d10a2
private def pairs39_0 := ([
    fromY 39 rowY0 z39,
    fromY 39 rowY4 z35,
    fromZ 39 rowZ21 y18,
    fromY 39 rowY32 z7,
    fromZ 39 rowZ0 y39,
    fromY 39 rowY44 z123,
    fromY 39 rowY52 z115,
    fromY 39 rowY60 z107,
    fromZ 39 rowZ106 y61,
    fromY 39 rowY68 z99,
    fromY 39 rowY76 z91,
    fromZ 39 rowZ85 y82,
    fromY 39 rowY92 z75,
    fromY 39 rowY96 z71,
    fromY 39 rowY100 z67,
    fromZ 39 rowZ64 y103,
    fromY 39 rowY108 z59,
    fromY 39 rowY116 z51,
    fromZ 39 rowZ42 y125] : List (Strip pairRep 39))
private def y1 := 0x47a6f49e8bd07a
private def y22 := 0x4146288508a014
private def y43 := 0x40660c81883006
private def y65 := 0x7f4be8fd0fa
private def y86 := 0x494728a50ca094
private def y107 := 0x48670ca18c3086
private def pairs43_0 := ([
    fromY 43 rowY0 z43,
    fromZ 43 rowZ42 y1,
    fromY 43 rowY4 z39,
    fromZ 43 rowZ21 y22,
    fromY 43 rowY32 z11,
    fromZ 43 rowZ0 y43,
    fromY 43 rowY44 z127,
    fromY 43 rowY52 z119,
    fromY 43 rowY60 z111,
    fromZ 43 rowZ106 y65,
    fromY 43 rowY68 z103,
    fromY 43 rowY76 z95,
    fromZ 43 rowZ85 y86,
    fromY 43 rowY92 z79,
    fromY 43 rowY96 z75,
    fromY 43 rowY100 z71,
    fromZ 43 rowZ64 y107,
    fromY 43 rowY108 z63,
    fromY 43 rowY116 z55] : List (Strip pairRep 43))
private def y5 := 0x4d27a4b48e90d2
private def y26 := 0x7d8bb0f60ec
private def y47 := 0x41e63c8788f01e
private def y69 := 0x4526a4948a9052
private def y90 := 0x46c6d89b0b606c
private def y111 := 0x49e73ca78cf09e
private def pairs47_0 := ([
    fromY 47 rowY0 z47,
    fromY 47 rowY4 z43,
    fromZ 47 rowZ42 y5,
    fromZ 47 rowZ21 y26,
    fromY 47 rowY32 z15,
    fromY 47 rowY44 z3,
    fromZ 47 rowZ0 y47,
    fromY 47 rowY52 z123,
    fromY 47 rowY60 z115,
    fromY 47 rowY68 z107,
    fromZ 47 rowZ106 y69,
    fromY 47 rowY76 z99,
    fromZ 47 rowZ85 y90,
    fromY 47 rowY92 z83,
    fromY 47 rowY96 z79,
    fromY 47 rowY100 z75,
    fromY 47 rowY108 z67,
    fromZ 47 rowZ64 y111,
    fromY 47 rowY116 z59] : List (Strip pairRep 47))
private def y9 := 0x4aa754aa8d50aa
private def y30 := 0x444688910a2044
private def y51 := 0x4b676cad8db0b6
private def y73 := 0x42a6548a89502a
private def y94 := 0x4c4788b10e20c4
private def y115 := 0x43666c8d89b036
private def pairs51_0 := ([
    fromY 51 rowY0 z51,
    fromY 51 rowY4 z47,
    fromZ 51 rowZ42 y9,
    fromZ 51 rowZ21 y30,
    fromY 51 rowY32 z19,
    fromY 51 rowY44 z7,
    fromZ 51 rowZ0 y51,
    fromY 51 rowY52 z127,
    fromY 51 rowY60 z119,
    fromY 51 rowY68 z111,
    fromZ 51 rowZ106 y73,
    fromY 51 rowY76 z103,
    fromY 51 rowY92 z87,
    fromZ 51 rowZ85 y94,
    fromY 51 rowY96 z83,
    fromY 51 rowY100 z79,
    fromY 51 rowY108 z71,
    fromZ 51 rowZ64 y115,
    fromY 51 rowY116 z63] : List (Strip pairRep 51))
private def y13 := 0x40260480881002
private def y34 := 0x41c6388708e01c
private def y55 := 0x4ce79cb38e70ce
private def y77 := 0x482704a08c1082
private def y98 := 0x49c738a70ce09c
private def y119 := 0x44e69c938a704e
private def pairs55_0 := ([
    fromY 55 rowY0 z55,
    fromY 55 rowY4 z51,
    fromZ 55 rowZ42 y13,
    fromY 55 rowY32 z23,
    fromZ 55 rowZ21 y34,
    fromY 55 rowY44 z11,
    fromY 55 rowY52 z3,
    fromZ 55 rowZ0 y55,
    fromY 55 rowY60 z123,
    fromY 55 rowY68 z115,
    fromY 55 rowY76 z107,
    fromZ 55 rowZ106 y77,
    fromY 55 rowY92 z91,
    fromY 55 rowY96 z87,
    fromZ 55 rowZ85 y98,
    fromY 55 rowY100 z83,
    fromY 55 rowY108 z75,
    fromY 55 rowY116 z67,
    fromZ 55 rowZ64 y119] : List (Strip pairRep 55))
private def y17 := 0x4da7b4b68ed0da
private def y38 := 0x4746e89d0ba074
private def y59 := 0x4666cc998b3066
private def y81 := 0x45a6b4968ad05a
private def y102 := 0x7e8bd0fa0f4
private def y123 := 0x4e67ccb98f30e6
private def pairs59_0 := ([
    fromY 59 rowY0 z59,
    fromY 59 rowY4 z55,
    fromZ 59 rowZ42 y17,
    fromY 59 rowY32 z27,
    fromZ 59 rowZ21 y38,
    fromY 59 rowY44 z15,
    fromY 59 rowY52 z7,
    fromZ 59 rowZ0 y59,
    fromY 59 rowY60 z127,
    fromY 59 rowY68 z119,
    fromY 59 rowY76 z111,
    fromZ 59 rowZ106 y81,
    fromY 59 rowY92 z95,
    fromY 59 rowY96 z91,
    fromY 59 rowY100 z87,
    fromZ 59 rowZ85 y102,
    fromY 59 rowY108 z79,
    fromY 59 rowY116 z71,
    fromZ 59 rowZ64 y123] : List (Strip pairRep 59))
private def y21 := 0x4326648c899032
private def y42 := 0x44c698930a604c
private def y63 := 0x47e6fc9f8bf07e
private def y85 := 0x4b2764ac8d90b2
private def y106 := 0x4cc798b30e60cc
private def y127 := 0x7fcbf8ff0fe
private def pairs63_0 := ([
    fromY 63 rowY0 z63,
    fromY 63 rowY4 z59,
    fromZ 63 rowZ42 y21,
    fromY 63 rowY32 z31,
    fromZ 63 rowZ21 y42,
    fromY 63 rowY44 z19,
    fromY 63 rowY52 z11,
    fromY 63 rowY60 z3,
    fromZ 63 rowZ0 y63,
    fromY 63 rowY68 z123,
    fromY 63 rowY76 z115,
    fromZ 63 rowZ106 y85,
    fromY 63 rowY92 z99,
    fromY 63 rowY96 z95,
    fromY 63 rowY100 z91,
    fromZ 63 rowZ85 y106,
    fromY 63 rowY108 z83,
    fromY 63 rowY116 z75,
    fromZ 63 rowZ64 y127] : List (Strip pairRep 63))
private def pairs67_0 := ([
    fromY 67 rowY0 z67,
    fromZ 67 rowZ64 y3,
    fromY 67 rowY4 z63,
    fromZ 67 rowZ42 y25,
    fromY 67 rowY32 z35,
    fromY 67 rowY44 z23,
    fromZ 67 rowZ21 y46,
    fromY 67 rowY52 z15,
    fromY 67 rowY60 z7,
    fromZ 67 rowZ0 y67,
    fromY 67 rowY68 z127,
    fromY 67 rowY76 z119,
    fromZ 67 rowZ106 y89,
    fromY 67 rowY92 z103,
    fromY 67 rowY96 z99,
    fromY 67 rowY100 z95,
    fromY 67 rowY108 z87,
    fromZ 67 rowZ85 y110,
    fromY 67 rowY116 z79] : List (Strip pairRep 67))
private def pairs71_0 := ([
    fromY 71 rowY0 z71,
    fromY 71 rowY4 z67,
    fromZ 71 rowZ64 y7,
    fromZ 71 rowZ42 y29,
    fromY 71 rowY32 z39,
    fromY 71 rowY44 z27,
    fromZ 71 rowZ21 y50,
    fromY 71 rowY52 z19,
    fromY 71 rowY60 z11,
    fromY 71 rowY68 z3,
    fromZ 71 rowZ0 y71,
    fromY 71 rowY76 z123,
    fromY 71 rowY92 z107,
    fromZ 71 rowZ106 y93,
    fromY 71 rowY96 z103,
    fromY 71 rowY100 z99,
    fromY 71 rowY108 z91,
    fromZ 71 rowZ85 y114,
    fromY 71 rowY116 z83] : List (Strip pairRep 71))
private def pairs75_0 := ([
    fromY 75 rowY0 z75,
    fromY 75 rowY4 z71,
    fromZ 75 rowZ64 y11,
    fromY 75 rowY32 z43,
    fromZ 75 rowZ42 y33,
    fromY 75 rowY44 z31,
    fromY 75 rowY52 z23,
    fromZ 75 rowZ21 y54,
    fromY 75 rowY60 z15,
    fromY 75 rowY68 z7,
    fromZ 75 rowZ0 y75,
    fromY 75 rowY76 z127,
    fromY 75 rowY92 z111,
    fromY 75 rowY96 z107,
    fromZ 75 rowZ106 y97,
    fromY 75 rowY100 z103,
    fromY 75 rowY108 z95,
    fromY 75 rowY116 z87,
    fromZ 75 rowZ85 y118] : List (Strip pairRep 75))
private def pairs79_0 := ([
    fromY 79 rowY0 z79,
    fromY 79 rowY4 z75,
    fromZ 79 rowZ64 y15,
    fromY 79 rowY32 z47,
    fromZ 79 rowZ42 y37,
    fromY 79 rowY44 z35,
    fromY 79 rowY52 z27,
    fromZ 79 rowZ21 y58,
    fromY 79 rowY60 z19,
    fromY 79 rowY68 z11,
    fromY 79 rowY76 z3,
    fromZ 79 rowZ0 y79,
    fromY 79 rowY92 z115,
    fromY 79 rowY96 z111,
    fromY 79 rowY100 z107,
    fromZ 79 rowZ106 y101,
    fromY 79 rowY108 z99,
    fromY 79 rowY116 z91,
    fromZ 79 rowZ85 y122] : List (Strip pairRep 79))
private def pairs83_0 := ([
    fromY 83 rowY0 z83,
    fromY 83 rowY4 z79,
    fromZ 83 rowZ64 y19,
    fromY 83 rowY32 z51,
    fromZ 83 rowZ42 y41,
    fromY 83 rowY44 z39,
    fromY 83 rowY52 z31,
    fromY 83 rowY60 z23,
    fromZ 83 rowZ21 y62,
    fromY 83 rowY68 z15,
    fromY 83 rowY76 z7,
    fromZ 83 rowZ0 y83,
    fromY 83 rowY92 z119,
    fromY 83 rowY96 z115,
    fromY 83 rowY100 z111,
    fromZ 83 rowZ106 y105,
    fromY 83 rowY108 z103,
    fromY 83 rowY116 z95,
    fromZ 83 rowZ85 y126] : List (Strip pairRep 83))
private def pairs87_0 := ([
    fromY 87 rowY0 z87,
    fromZ 87 rowZ85 y2,
    fromY 87 rowY4 z83,
    fromZ 87 rowZ64 y23,
    fromY 87 rowY32 z55,
    fromY 87 rowY44 z43,
    fromZ 87 rowZ42 y45,
    fromY 87 rowY52 z35,
    fromY 87 rowY60 z27,
    fromZ 87 rowZ21 y66,
    fromY 87 rowY68 z19,
    fromY 87 rowY76 z11,
    fromZ 87 rowZ0 y87,
    fromY 87 rowY92 z123,
    fromY 87 rowY96 z119,
    fromY 87 rowY100 z115,
    fromY 87 rowY108 z107,
    fromZ 87 rowZ106 y109,
    fromY 87 rowY116 z99] : List (Strip pairRep 87))
private def pairs91_0 := ([
    fromY 91 rowY0 z91,
    fromY 91 rowY4 z87,
    fromZ 91 rowZ85 y6,
    fromZ 91 rowZ64 y27,
    fromY 91 rowY32 z59,
    fromY 91 rowY44 z47,
    fromZ 91 rowZ42 y49,
    fromY 91 rowY52 z39,
    fromY 91 rowY60 z31,
    fromY 91 rowY68 z23,
    fromZ 91 rowZ21 y70,
    fromY 91 rowY76 z15,
    fromZ 91 rowZ0 y91,
    fromY 91 rowY92 z127,
    fromY 91 rowY96 z123,
    fromY 91 rowY100 z119,
    fromY 91 rowY108 z111,
    fromZ 91 rowZ106 y113,
    fromY 91 rowY116 z103] : List (Strip pairRep 91))
private def pairs95_0 := ([
    fromY 95 rowY0 z95,
    fromY 95 rowY4 z91,
    fromZ 95 rowZ85 y10,
    fromZ 95 rowZ64 y31,
    fromY 95 rowY32 z63,
    fromY 95 rowY44 z51,
    fromY 95 rowY52 z43,
    fromZ 95 rowZ42 y53,
    fromY 95 rowY60 z35,
    fromY 95 rowY68 z27,
    fromZ 95 rowZ21 y74,
    fromY 95 rowY76 z19,
    fromY 95 rowY92 z3,
    fromZ 95 rowZ0 y95,
    fromY 95 rowY96 z127,
    fromY 95 rowY100 z123,
    fromY 95 rowY108 z115,
    fromY 95 rowY116 z107,
    fromZ 95 rowZ106 y117] : List (Strip pairRep 95))
private def pairs99_0 := ([
    fromY 99 rowY0 z99,
    fromY 99 rowY4 z95,
    fromZ 99 rowZ85 y14,
    fromY 99 rowY32 z67,
    fromZ 99 rowZ64 y35,
    fromY 99 rowY44 z55,
    fromY 99 rowY52 z47,
    fromZ 99 rowZ42 y57,
    fromY 99 rowY60 z39,
    fromY 99 rowY68 z31,
    fromY 99 rowY76 z23,
    fromZ 99 rowZ21 y78,
    fromY 99 rowY92 z7,
    fromY 99 rowY96 z3,
    fromZ 99 rowZ0 y99,
    fromY 99 rowY100 z127,
    fromY 99 rowY108 z119,
    fromY 99 rowY116 z111,
    fromZ 99 rowZ106 y121] : List (Strip pairRep 99))
private def pairs103_0 := ([
    fromY 103 rowY0 z103,
    fromY 103 rowY4 z99,
    fromZ 103 rowZ85 y18,
    fromY 103 rowY32 z71,
    fromZ 103 rowZ64 y39,
    fromY 103 rowY44 z59,
    fromY 103 rowY52 z51,
    fromY 103 rowY60 z43,
    fromZ 103 rowZ42 y61,
    fromY 103 rowY68 z35,
    fromY 103 rowY76 z27,
    fromZ 103 rowZ21 y82,
    fromY 103 rowY92 z11,
    fromY 103 rowY96 z7,
    fromY 103 rowY100 z3,
    fromZ 103 rowZ0 y103,
    fromY 103 rowY108 z123,
    fromY 103 rowY116 z115,
    fromZ 103 rowZ106 y125] : List (Strip pairRep 103))
private def pairs107_0 := ([
    fromY 107 rowY0 z107,
    fromZ 107 rowZ106 y1,
    fromY 107 rowY4 z103,
    fromZ 107 rowZ85 y22,
    fromY 107 rowY32 z75,
    fromZ 107 rowZ64 y43,
    fromY 107 rowY44 z63,
    fromY 107 rowY52 z55,
    fromY 107 rowY60 z47,
    fromZ 107 rowZ42 y65,
    fromY 107 rowY68 z39,
    fromY 107 rowY76 z31,
    fromZ 107 rowZ21 y86,
    fromY 107 rowY92 z15,
    fromY 107 rowY96 z11,
    fromY 107 rowY100 z7,
    fromZ 107 rowZ0 y107,
    fromY 107 rowY108 z127,
    fromY 107 rowY116 z119] : List (Strip pairRep 107))
private def pairs111_0 := ([
    fromY 111 rowY0 z111,
    fromY 111 rowY4 z107,
    fromZ 111 rowZ106 y5,
    fromZ 111 rowZ85 y26,
    fromY 111 rowY32 z79,
    fromY 111 rowY44 z67,
    fromZ 111 rowZ64 y47,
    fromY 111 rowY52 z59,
    fromY 111 rowY60 z51,
    fromY 111 rowY68 z43,
    fromZ 111 rowZ42 y69,
    fromY 111 rowY76 z35,
    fromZ 111 rowZ21 y90,
    fromY 111 rowY92 z19,
    fromY 111 rowY96 z15,
    fromY 111 rowY100 z11,
    fromY 111 rowY108 z3,
    fromZ 111 rowZ0 y111,
    fromY 111 rowY116 z123] : List (Strip pairRep 111))
private def pairs115_0 := ([
    fromY 115 rowY0 z115,
    fromY 115 rowY4 z111,
    fromZ 115 rowZ106 y9,
    fromZ 115 rowZ85 y30,
    fromY 115 rowY32 z83,
    fromY 115 rowY44 z71,
    fromZ 115 rowZ64 y51,
    fromY 115 rowY52 z63,
    fromY 115 rowY60 z55,
    fromY 115 rowY68 z47,
    fromZ 115 rowZ42 y73,
    fromY 115 rowY76 z39,
    fromY 115 rowY92 z23,
    fromZ 115 rowZ21 y94,
    fromY 115 rowY96 z19,
    fromY 115 rowY100 z15,
    fromY 115 rowY108 z7,
    fromZ 115 rowZ0 y115,
    fromY 115 rowY116 z127] : List (Strip pairRep 115))
private def pairs119_0 := ([
    fromY 119 rowY0 z119,
    fromY 119 rowY4 z115,
    fromZ 119 rowZ106 y13,
    fromY 119 rowY32 z87,
    fromZ 119 rowZ85 y34,
    fromY 119 rowY44 z75,
    fromY 119 rowY52 z67,
    fromZ 119 rowZ64 y55,
    fromY 119 rowY60 z59,
    fromY 119 rowY68 z51,
    fromY 119 rowY76 z43,
    fromZ 119 rowZ42 y77,
    fromY 119 rowY92 z27,
    fromY 119 rowY96 z23,
    fromZ 119 rowZ21 y98,
    fromY 119 rowY100 z19,
    fromY 119 rowY108 z11,
    fromY 119 rowY116 z3,
    fromZ 119 rowZ0 y119] : List (Strip pairRep 119))
private def pairs123_0 := ([
    fromY 123 rowY0 z123,
    fromY 123 rowY4 z119,
    fromZ 123 rowZ106 y17,
    fromY 123 rowY32 z91,
    fromZ 123 rowZ85 y38,
    fromY 123 rowY44 z79,
    fromY 123 rowY52 z71,
    fromZ 123 rowZ64 y59,
    fromY 123 rowY60 z63,
    fromY 123 rowY68 z55,
    fromY 123 rowY76 z47,
    fromZ 123 rowZ42 y81,
    fromY 123 rowY92 z31,
    fromY 123 rowY96 z27,
    fromY 123 rowY100 z23,
    fromZ 123 rowZ21 y102,
    fromY 123 rowY108 z15,
    fromY 123 rowY116 z7,
    fromZ 123 rowZ0 y123] : List (Strip pairRep 123))
private def pairs127_0 := ([
    fromY 127 rowY0 z127,
    fromY 127 rowY4 z123,
    fromZ 127 rowZ106 y21,
    fromY 127 rowY32 z95,
    fromZ 127 rowZ85 y42,
    fromY 127 rowY44 z83,
    fromY 127 rowY52 z75,
    fromY 127 rowY60 z67,
    fromZ 127 rowZ64 y63,
    fromY 127 rowY68 z59,
    fromY 127 rowY76 z51,
    fromZ 127 rowZ42 y85,
    fromY 127 rowY92 z35,
    fromY 127 rowY96 z31,
    fromY 127 rowY100 z27,
    fromZ 127 rowZ21 y106,
    fromY 127 rowY108 z19,
    fromY 127 rowY116 z11,
    fromZ 127 rowZ0 y127] : List (Strip pairRep 127))
private def rowZ2 := mkRow Z 2 0xb435068b4e1903085e0b966c2c0550a4142c784c092118225830801
private def rowZ125 := mkRow Z 125 0x1676b4566a7b3763ec1d7d0f99deb5d5faa753426647a774be91d1d03985e85d
private def rowZ120 := mkRow Z 120 0x2b4d099531261c3e9712ca564ab84d2824d49492703a444829
private def rowY12 := mkRow Y 12 0x9912d63ac357eaf21dab7566abd5642b54ea8d4fa9c836a5d49a8f51902d43a835
private def rowZ114 := mkRow Z 114 0x159682ca590d115f2b8564ac1962a6540a694c31451ca21412806
private def rowY20 := mkRow Y 20 0x9731e63c4397f2ee5bcb78672be55ca794f08e4fc9b92f25e09c8f91721e43c039
private def rowZ109 := mkRow Z 109 0x164698cd89ad34638c11762d61ab3515e2a45189d83ac744b89111621602b051
private def rowZ104 := mkRow Z 104 0x163696d2899b1b606bad750d3576a8d45a8a0e696d21a2b45404d
private def rowY28 := mkRow Y 28 0x95b1b616c287daeb5b6b2d650bb556a6d45a8a0f69ad2da4b4940ed15a1b416828
private def rowZ98 := mkRow Z 98 0x15daaccf99330e5fb3d96f2c655ca764b27e4cc9391ec3643c819
private def rowY36 := mkRow Y 36 0x9b12c638c317e2f61d8b71662bc56c2b14e28c4f89d83625c4988f11b02c438831
private def rowZ93 := mkRow Z 93 0x5559eb2562444686af55bab15590b195aa553ea654a414626a3543a815
private def rowZ88 := mkRow Z 88 0x160690cc193118600ba1682c6170a81442704cc16120228420818
private def rowZ82 := mkRow Z 82 0x15f68ece697b175feb9d6cccf56ea7d43a798de95d1fa2743303d
private def rowZ77 := mkRow Z 77 0x15269c5369d322614bc9770ed9b4b095529251c2363d2624948c91702d834809
private def rowZ72 := mkRow Z 72 0x1622a2ce590b096043c56cac1552a8848a794c292521031432805
private def rowZ66 := mkRow Z 66 0x2b8d1196315a28bf1722cc56b2d14e2844d89562a23c448831
private def rowZ61 := mkRow Z 61 0x15b686cad95129a26bed71acb59432659a9b5069ad350698a68ed11a0b414026
private def rowZ56 := mkRow Z 56 0x16669ccf89b31e60cbb96f0d657ca994727e0ec9792322e43c059
private def rowZ50 := mkRow Z 50 0x1656a35359ab1d60abc676ad557aa9548c8d4ea97522a3185a855
private def rowY84 := mkRow Y 84 0x9b32662cc197f0f65ccb59632be16ca994b2864fc1d93325648c8f81b22642c819
private def rowZ45 := mkRow Z 45 0x1662cb561a0328620c1882cf85c0b21582a614b261402684a091822c38440821
private def rowZ40 := mkRow Z 40 0x2aecfd93b1a21ebdd6fac75742bd4ba7f4ce96827a3743e81d
private def rowZ34 := mkRow Z 34 0x162694cc996d1a604ba9692cd974a89452724db1692122a424836
private def rowZ29 := mkRow Z 29 0x161692d08a0d31632c0574ae21c33455caa1512a0840c714b290514a22043045
private def rowZ24 := mkRow Z 24 0x1562a8cf19230c5ec3d16e2c4558a584a27c4c89311b034438811
private def rowZ18 := mkRow Z 18 0x2a6ced91b0b6133cd6dac3556aa649a7b4c692d24c3343680d
private def rowZ13 := mkRow Z 13 0x579a332e63c4768b2fe5ccb395f0bd96ca794326e4bc1762b23e44c839
private def rowZ8 := mkRow Z 8 0x15d68acc896b155fab95690cd56aa7542a720da9551ea25424035
private def rowY124 := mkRow Y 124 0x97b1f63443d7faef5beb6867abf55ea7d4d08f4fe9bd2fa5a09e8fd17a1f43403d
private def pairs3_1 := ([
    fromY 3 rowY0 z3,
    fromZ 3 rowZ2 y1,
    fromZ 3 rowZ0 y3,
    fromY 3 rowY4 z127,
    fromZ 3 rowZ125 y6,
    fromZ 3 rowZ120 y11,
    fromY 3 rowY12 z119,
    fromZ 3 rowZ114 y17,
    fromY 3 rowY20 z111,
    fromZ 3 rowZ109 y22,
    fromZ 3 rowZ106 y25,
    fromZ 3 rowZ104 y27,
    fromY 3 rowY28 z103,
    fromY 3 rowY32 z99,
    fromZ 3 rowZ98 y33,
    fromY 3 rowY36 z95,
    fromZ 3 rowZ93 y38,
    fromZ 3 rowZ88 y43,
    fromY 3 rowY44 z87,
    fromZ 3 rowZ85 y46,
    fromZ 3 rowZ82 y49,
    fromY 3 rowY52 z79,
    fromZ 3 rowZ77 y54,
    fromZ 3 rowZ72 y59,
    fromY 3 rowY60 z71,
    fromZ 3 rowZ66 y65,
    fromZ 3 rowZ64 y67,
    fromY 3 rowY68 z63,
    fromZ 3 rowZ61 y70,
    fromZ 3 rowZ56 y75,
    fromY 3 rowY76 z55,
    fromZ 3 rowZ50 y81,
    fromY 3 rowY84 z47,
    fromZ 3 rowZ45 y86,
    fromZ 3 rowZ42 y89,
    fromZ 3 rowZ40 y91,
    fromY 3 rowY92 z39,
    fromY 3 rowY96 z35,
    fromZ 3 rowZ34 y97,
    fromY 3 rowY100 z31,
    fromZ 3 rowZ29 y102,
    fromZ 3 rowZ24 y107,
    fromY 3 rowY108 z23,
    fromZ 3 rowZ21 y110,
    fromZ 3 rowZ18 y113,
    fromY 3 rowY116 z15,
    fromZ 3 rowZ13 y118,
    fromZ 3 rowZ8 y123,
    fromY 3 rowY124 z7] : List (Strip pairRep 3))
private def pairs7_1 := ([
    fromY 7 rowY0 z7,
    fromY 7 rowY4 z3,
    fromZ 7 rowZ2 y5,
    fromZ 7 rowZ0 y7,
    fromZ 7 rowZ125 y10,
    fromY 7 rowY12 z123,
    fromZ 7 rowZ120 y15,
    fromY 7 rowY20 z115,
    fromZ 7 rowZ114 y21,
    fromZ 7 rowZ109 y26,
    fromY 7 rowY28 z107,
    fromZ 7 rowZ106 y29,
    fromZ 7 rowZ104 y31,
    fromY 7 rowY32 z103,
    fromY 7 rowY36 z99,
    fromZ 7 rowZ98 y37,
    fromZ 7 rowZ93 y42,
    fromY 7 rowY44 z91,
    fromZ 7 rowZ88 y47,
    fromZ 7 rowZ85 y50,
    fromY 7 rowY52 z83,
    fromZ 7 rowZ82 y53,
    fromZ 7 rowZ77 y58,
    fromY 7 rowY60 z75,
    fromZ 7 rowZ72 y63,
    fromY 7 rowY68 z67,
    fromZ 7 rowZ66 y69,
    fromZ 7 rowZ64 y71,
    fromZ 7 rowZ61 y74,
    fromY 7 rowY76 z59,
    fromZ 7 rowZ56 y79,
    fromY 7 rowY84 z51,
    fromZ 7 rowZ50 y85,
    fromZ 7 rowZ45 y90,
    fromY 7 rowY92 z43,
    fromZ 7 rowZ42 y93,
    fromZ 7 rowZ40 y95,
    fromY 7 rowY96 z39,
    fromY 7 rowY100 z35,
    fromZ 7 rowZ34 y101,
    fromZ 7 rowZ29 y106,
    fromY 7 rowY108 z27,
    fromZ 7 rowZ24 y111,
    fromZ 7 rowZ21 y114,
    fromY 7 rowY116 z19,
    fromZ 7 rowZ18 y117,
    fromZ 7 rowZ13 y122,
    fromY 7 rowY124 z11,
    fromZ 7 rowZ8 y127] : List (Strip pairRep 7))
private def pairs11_1 := ([
    fromY 11 rowY0 z11,
    fromZ 11 rowZ8 y3,
    fromY 11 rowY4 z7,
    fromZ 11 rowZ2 y9,
    fromZ 11 rowZ0 y11,
    fromY 11 rowY12 z127,
    fromZ 11 rowZ125 y14,
    fromZ 11 rowZ120 y19,
    fromY 11 rowY20 z119,
    fromZ 11 rowZ114 y25,
    fromY 11 rowY28 z111,
    fromZ 11 rowZ109 y30,
    fromY 11 rowY32 z107,
    fromZ 11 rowZ106 y33,
    fromZ 11 rowZ104 y35,
    fromY 11 rowY36 z103,
    fromZ 11 rowZ98 y41,
    fromY 11 rowY44 z95,
    fromZ 11 rowZ93 y46,
    fromZ 11 rowZ88 y51,
    fromY 11 rowY52 z87,
    fromZ 11 rowZ85 y54,
    fromZ 11 rowZ82 y57,
    fromY 11 rowY60 z79,
    fromZ 11 rowZ77 y62,
    fromZ 11 rowZ72 y67,
    fromY 11 rowY68 z71,
    fromZ 11 rowZ66 y73,
    fromZ 11 rowZ64 y75,
    fromY 11 rowY76 z63,
    fromZ 11 rowZ61 y78,
    fromZ 11 rowZ56 y83,
    fromY 11 rowY84 z55,
    fromZ 11 rowZ50 y89,
    fromY 11 rowY92 z47,
    fromZ 11 rowZ45 y94,
    fromY 11 rowY96 z43,
    fromZ 11 rowZ42 y97,
    fromZ 11 rowZ40 y99,
    fromY 11 rowY100 z39,
    fromZ 11 rowZ34 y105,
    fromY 11 rowY108 z31,
    fromZ 11 rowZ29 y110,
    fromZ 11 rowZ24 y115,
    fromY 11 rowY116 z23,
    fromZ 11 rowZ21 y118,
    fromZ 11 rowZ18 y121,
    fromY 11 rowY124 z15,
    fromZ 11 rowZ13 y126] : List (Strip pairRep 11))
private def pairs15_1 := ([
    fromY 15 rowY0 z15,
    fromZ 15 rowZ13 y2,
    fromY 15 rowY4 z11,
    fromZ 15 rowZ8 y7,
    fromY 15 rowY12 z3,
    fromZ 15 rowZ2 y13,
    fromZ 15 rowZ0 y15,
    fromZ 15 rowZ125 y18,
    fromY 15 rowY20 z123,
    fromZ 15 rowZ120 y23,
    fromY 15 rowY28 z115,
    fromZ 15 rowZ114 y29,
    fromY 15 rowY32 z111,
    fromZ 15 rowZ109 y34,
    fromY 15 rowY36 z107,
    fromZ 15 rowZ106 y37,
    fromZ 15 rowZ104 y39,
    fromY 15 rowY44 z99,
    fromZ 15 rowZ98 y45,
    fromZ 15 rowZ93 y50,
    fromY 15 rowY52 z91,
    fromZ 15 rowZ88 y55,
    fromZ 15 rowZ85 y58,
    fromY 15 rowY60 z83,
    fromZ 15 rowZ82 y61,
    fromZ 15 rowZ77 y66,
    fromY 15 rowY68 z75,
    fromZ 15 rowZ72 y71,
    fromY 15 rowY76 z67,
    fromZ 15 rowZ66 y77,
    fromZ 15 rowZ64 y79,
    fromZ 15 rowZ61 y82,
    fromY 15 rowY84 z59,
    fromZ 15 rowZ56 y87,
    fromY 15 rowY92 z51,
    fromZ 15 rowZ50 y93,
    fromY 15 rowY96 z47,
    fromZ 15 rowZ45 y98,
    fromY 15 rowY100 z43,
    fromZ 15 rowZ42 y101,
    fromZ 15 rowZ40 y103,
    fromY 15 rowY108 z35,
    fromZ 15 rowZ34 y109,
    fromZ 15 rowZ29 y114,
    fromY 15 rowY116 z27,
    fromZ 15 rowZ24 y119,
    fromZ 15 rowZ21 y122,
    fromY 15 rowY124 z19,
    fromZ 15 rowZ18 y125] : List (Strip pairRep 15))
private def pairs19_1 := ([
    fromY 19 rowY0 z19,
    fromZ 19 rowZ18 y1,
    fromY 19 rowY4 z15,
    fromZ 19 rowZ13 y6,
    fromZ 19 rowZ8 y11,
    fromY 19 rowY12 z7,
    fromZ 19 rowZ2 y17,
    fromZ 19 rowZ0 y19,
    fromY 19 rowY20 z127,
    fromZ 19 rowZ125 y22,
    fromZ 19 rowZ120 y27,
    fromY 19 rowY28 z119,
    fromY 19 rowY32 z115,
    fromZ 19 rowZ114 y33,
    fromY 19 rowY36 z111,
    fromZ 19 rowZ109 y38,
    fromZ 19 rowZ106 y41,
    fromZ 19 rowZ104 y43,
    fromY 19 rowY44 z103,
    fromZ 19 rowZ98 y49,
    fromY 19 rowY52 z95,
    fromZ 19 rowZ93 y54,
    fromZ 19 rowZ88 y59,
    fromY 19 rowY60 z87,
    fromZ 19 rowZ85 y62,
    fromZ 19 rowZ82 y65,
    fromY 19 rowY68 z79,
    fromZ 19 rowZ77 y70,
    fromZ 19 rowZ72 y75,
    fromY 19 rowY76 z71,
    fromZ 19 rowZ66 y81,
    fromZ 19 rowZ64 y83,
    fromY 19 rowY84 z63,
    fromZ 19 rowZ61 y86,
    fromZ 19 rowZ56 y91,
    fromY 19 rowY92 z55,
    fromY 19 rowY96 z51,
    fromZ 19 rowZ50 y97,
    fromY 19 rowY100 z47,
    fromZ 19 rowZ45 y102,
    fromZ 19 rowZ42 y105,
    fromZ 19 rowZ40 y107,
    fromY 19 rowY108 z39,
    fromZ 19 rowZ34 y113,
    fromY 19 rowY116 z31,
    fromZ 19 rowZ29 y118,
    fromZ 19 rowZ24 y123,
    fromY 19 rowY124 z23,
    fromZ 19 rowZ21 y126] : List (Strip pairRep 19))
private def pairs23_1 := ([
    fromY 23 rowY0 z23,
    fromZ 23 rowZ21 y2,
    fromY 23 rowY4 z19,
    fromZ 23 rowZ18 y5,
    fromZ 23 rowZ13 y10,
    fromY 23 rowY12 z11,
    fromZ 23 rowZ8 y15,
    fromY 23 rowY20 z3,
    fromZ 23 rowZ2 y21,
    fromZ 23 rowZ0 y23,
    fromZ 23 rowZ125 y26,
    fromY 23 rowY28 z123,
    fromZ 23 rowZ120 y31,
    fromY 23 rowY32 z119,
    fromY 23 rowY36 z115,
    fromZ 23 rowZ114 y37,
    fromZ 23 rowZ109 y42,
    fromY 23 rowY44 z107,
    fromZ 23 rowZ106 y45,
    fromZ 23 rowZ104 y47,
    fromY 23 rowY52 z99,
    fromZ 23 rowZ98 y53,
    fromZ 23 rowZ93 y58,
    fromY 23 rowY60 z91,
    fromZ 23 rowZ88 y63,
    fromZ 23 rowZ85 y66,
    fromY 23 rowY68 z83,
    fromZ 23 rowZ82 y69,
    fromZ 23 rowZ77 y74,
    fromY 23 rowY76 z75,
    fromZ 23 rowZ72 y79,
    fromY 23 rowY84 z67,
    fromZ 23 rowZ66 y85,
    fromZ 23 rowZ64 y87,
    fromZ 23 rowZ61 y90,
    fromY 23 rowY92 z59,
    fromZ 23 rowZ56 y95,
    fromY 23 rowY96 z55,
    fromY 23 rowY100 z51,
    fromZ 23 rowZ50 y101,
    fromZ 23 rowZ45 y106,
    fromY 23 rowY108 z43,
    fromZ 23 rowZ42 y109,
    fromZ 23 rowZ40 y111,
    fromY 23 rowY116 z35,
    fromZ 23 rowZ34 y117,
    fromZ 23 rowZ29 y122,
    fromY 23 rowY124 z27,
    fromZ 23 rowZ24 y127] : List (Strip pairRep 23))
private def pairs27_1 := ([
    fromY 27 rowY0 z27,
    fromZ 27 rowZ24 y3,
    fromY 27 rowY4 z23,
    fromZ 27 rowZ21 y6,
    fromZ 27 rowZ18 y9,
    fromY 27 rowY12 z15,
    fromZ 27 rowZ13 y14,
    fromZ 27 rowZ8 y19,
    fromY 27 rowY20 z7,
    fromZ 27 rowZ2 y25,
    fromZ 27 rowZ0 y27,
    fromY 27 rowY28 z127,
    fromZ 27 rowZ125 y30,
    fromY 27 rowY32 z123,
    fromZ 27 rowZ120 y35,
    fromY 27 rowY36 z119,
    fromZ 27 rowZ114 y41,
    fromY 27 rowY44 z111,
    fromZ 27 rowZ109 y46,
    fromZ 27 rowZ106 y49,
    fromZ 27 rowZ104 y51,
    fromY 27 rowY52 z103,
    fromZ 27 rowZ98 y57,
    fromY 27 rowY60 z95,
    fromZ 27 rowZ93 y62,
    fromZ 27 rowZ88 y67,
    fromY 27 rowY68 z87,
    fromZ 27 rowZ85 y70,
    fromZ 27 rowZ82 y73,
    fromY 27 rowY76 z79,
    fromZ 27 rowZ77 y78,
    fromZ 27 rowZ72 y83,
    fromY 27 rowY84 z71,
    fromZ 27 rowZ66 y89,
    fromZ 27 rowZ64 y91,
    fromY 27 rowY92 z63,
    fromZ 27 rowZ61 y94,
    fromY 27 rowY96 z59,
    fromZ 27 rowZ56 y99,
    fromY 27 rowY100 z55,
    fromZ 27 rowZ50 y105,
    fromY 27 rowY108 z47,
    fromZ 27 rowZ45 y110,
    fromZ 27 rowZ42 y113,
    fromZ 27 rowZ40 y115,
    fromY 27 rowY116 z39,
    fromZ 27 rowZ34 y121,
    fromY 27 rowY124 z31,
    fromZ 27 rowZ29 y126] : List (Strip pairRep 27))
private def pairs31_1 := ([
    fromY 31 rowY0 z31,
    fromZ 31 rowZ29 y2,
    fromY 31 rowY4 z27,
    fromZ 31 rowZ24 y7,
    fromZ 31 rowZ21 y10,
    fromY 31 rowY12 z19,
    fromZ 31 rowZ18 y13,
    fromZ 31 rowZ13 y18,
    fromY 31 rowY20 z11,
    fromZ 31 rowZ8 y23,
    fromY 31 rowY28 z3,
    fromZ 31 rowZ2 y29,
    fromZ 31 rowZ0 y31,
    fromY 31 rowY32 z127,
    fromZ 31 rowZ125 y34,
    fromY 31 rowY36 z123,
    fromZ 31 rowZ120 y39,
    fromY 31 rowY44 z115,
    fromZ 31 rowZ114 y45,
    fromZ 31 rowZ109 y50,
    fromY 31 rowY52 z107,
    fromZ 31 rowZ106 y53,
    fromZ 31 rowZ104 y55,
    fromY 31 rowY60 z99,
    fromZ 31 rowZ98 y61,
    fromZ 31 rowZ93 y66,
    fromY 31 rowY68 z91,
    fromZ 31 rowZ88 y71,
    fromZ 31 rowZ85 y74,
    fromY 31 rowY76 z83,
    fromZ 31 rowZ82 y77,
    fromZ 31 rowZ77 y82,
    fromY 31 rowY84 z75,
    fromZ 31 rowZ72 y87,
    fromY 31 rowY92 z67,
    fromZ 31 rowZ66 y93,
    fromZ 31 rowZ64 y95,
    fromY 31 rowY96 z63,
    fromZ 31 rowZ61 y98,
    fromY 31 rowY100 z59,
    fromZ 31 rowZ56 y103,
    fromY 31 rowY108 z51,
    fromZ 31 rowZ50 y109,
    fromZ 31 rowZ45 y114,
    fromY 31 rowY116 z43,
    fromZ 31 rowZ42 y117,
    fromZ 31 rowZ40 y119,
    fromY 31 rowY124 z35,
    fromZ 31 rowZ34 y125] : List (Strip pairRep 31))
private def pairs35_1 := ([
    fromY 35 rowY0 z35,
    fromZ 35 rowZ34 y1,
    fromY 35 rowY4 z31,
    fromZ 35 rowZ29 y6,
    fromZ 35 rowZ24 y11,
    fromY 35 rowY12 z23,
    fromZ 35 rowZ21 y14,
    fromZ 35 rowZ18 y17,
    fromY 35 rowY20 z15,
    fromZ 35 rowZ13 y22,
    fromZ 35 rowZ8 y27,
    fromY 35 rowY28 z7,
    fromY 35 rowY32 z3,
    fromZ 35 rowZ2 y33,
    fromZ 35 rowZ0 y35,
    fromY 35 rowY36 z127,
    fromZ 35 rowZ125 y38,
    fromZ 35 rowZ120 y43,
    fromY 35 rowY44 z119,
    fromZ 35 rowZ114 y49,
    fromY 35 rowY52 z111,
    fromZ 35 rowZ109 y54,
    fromZ 35 rowZ106 y57,
    fromZ 35 rowZ104 y59,
    fromY 35 rowY60 z103,
    fromZ 35 rowZ98 y65,
    fromY 35 rowY68 z95,
    fromZ 35 rowZ93 y70,
    fromZ 35 rowZ88 y75,
    fromY 35 rowY76 z87,
    fromZ 35 rowZ85 y78,
    fromZ 35 rowZ82 y81,
    fromY 35 rowY84 z79,
    fromZ 35 rowZ77 y86,
    fromZ 35 rowZ72 y91,
    fromY 35 rowY92 z71,
    fromY 35 rowY96 z67,
    fromZ 35 rowZ66 y97,
    fromZ 35 rowZ64 y99,
    fromY 35 rowY100 z63,
    fromZ 35 rowZ61 y102,
    fromZ 35 rowZ56 y107,
    fromY 35 rowY108 z55,
    fromZ 35 rowZ50 y113,
    fromY 35 rowY116 z47,
    fromZ 35 rowZ45 y118,
    fromZ 35 rowZ42 y121,
    fromZ 35 rowZ40 y123,
    fromY 35 rowY124 z39] : List (Strip pairRep 35))
private def pairs39_1 := ([
    fromY 39 rowY0 z39,
    fromY 39 rowY4 z35,
    fromZ 39 rowZ34 y5,
    fromZ 39 rowZ29 y10,
    fromY 39 rowY12 z27,
    fromZ 39 rowZ24 y15,
    fromZ 39 rowZ21 y18,
    fromY 39 rowY20 z19,
    fromZ 39 rowZ18 y21,
    fromZ 39 rowZ13 y26,
    fromY 39 rowY28 z11,
    fromZ 39 rowZ8 y31,
    fromY 39 rowY32 z7,
    fromY 39 rowY36 z3,
    fromZ 39 rowZ2 y37,
    fromZ 39 rowZ0 y39,
    fromZ 39 rowZ125 y42,
    fromY 39 rowY44 z123,
    fromZ 39 rowZ120 y47,
    fromY 39 rowY52 z115,
    fromZ 39 rowZ114 y53,
    fromZ 39 rowZ109 y58,
    fromY 39 rowY60 z107,
    fromZ 39 rowZ106 y61,
    fromZ 39 rowZ104 y63,
    fromY 39 rowY68 z99,
    fromZ 39 rowZ98 y69,
    fromZ 39 rowZ93 y74,
    fromY 39 rowY76 z91,
    fromZ 39 rowZ88 y79,
    fromZ 39 rowZ85 y82,
    fromY 39 rowY84 z83,
    fromZ 39 rowZ82 y85,
    fromZ 39 rowZ77 y90,
    fromY 39 rowY92 z75,
    fromZ 39 rowZ72 y95,
    fromY 39 rowY96 z71,
    fromY 39 rowY100 z67,
    fromZ 39 rowZ66 y101,
    fromZ 39 rowZ64 y103,
    fromZ 39 rowZ61 y106,
    fromY 39 rowY108 z59,
    fromZ 39 rowZ56 y111,
    fromY 39 rowY116 z51,
    fromZ 39 rowZ50 y117,
    fromZ 39 rowZ45 y122,
    fromY 39 rowY124 z43,
    fromZ 39 rowZ42 y125,
    fromZ 39 rowZ40 y127] : List (Strip pairRep 39))
private def pairs43_1 := ([
    fromY 43 rowY0 z43,
    fromZ 43 rowZ42 y1,
    fromZ 43 rowZ40 y3,
    fromY 43 rowY4 z39,
    fromZ 43 rowZ34 y9,
    fromY 43 rowY12 z31,
    fromZ 43 rowZ29 y14,
    fromZ 43 rowZ24 y19,
    fromY 43 rowY20 z23,
    fromZ 43 rowZ21 y22,
    fromZ 43 rowZ18 y25,
    fromY 43 rowY28 z15,
    fromZ 43 rowZ13 y30,
    fromY 43 rowY32 z11,
    fromZ 43 rowZ8 y35,
    fromY 43 rowY36 z7,
    fromZ 43 rowZ2 y41,
    fromZ 43 rowZ0 y43,
    fromY 43 rowY44 z127,
    fromZ 43 rowZ125 y46,
    fromZ 43 rowZ120 y51,
    fromY 43 rowY52 z119,
    fromZ 43 rowZ114 y57,
    fromY 43 rowY60 z111,
    fromZ 43 rowZ109 y62,
    fromZ 43 rowZ106 y65,
    fromZ 43 rowZ104 y67,
    fromY 43 rowY68 z103,
    fromZ 43 rowZ98 y73,
    fromY 43 rowY76 z95,
    fromZ 43 rowZ93 y78,
    fromZ 43 rowZ88 y83,
    fromY 43 rowY84 z87,
    fromZ 43 rowZ85 y86,
    fromZ 43 rowZ82 y89,
    fromY 43 rowY92 z79,
    fromZ 43 rowZ77 y94,
    fromY 43 rowY96 z75,
    fromZ 43 rowZ72 y99,
    fromY 43 rowY100 z71,
    fromZ 43 rowZ66 y105,
    fromZ 43 rowZ64 y107,
    fromY 43 rowY108 z63,
    fromZ 43 rowZ61 y110,
    fromZ 43 rowZ56 y115,
    fromY 43 rowY116 z55,
    fromZ 43 rowZ50 y121,
    fromY 43 rowY124 z47,
    fromZ 43 rowZ45 y126] : List (Strip pairRep 43))
private def pairs47_1 := ([
    fromY 47 rowY0 z47,
    fromZ 47 rowZ45 y2,
    fromY 47 rowY4 z43,
    fromZ 47 rowZ42 y5,
    fromZ 47 rowZ40 y7,
    fromY 47 rowY12 z35,
    fromZ 47 rowZ34 y13,
    fromZ 47 rowZ29 y18,
    fromY 47 rowY20 z27,
    fromZ 47 rowZ24 y23,
    fromZ 47 rowZ21 y26,
    fromY 47 rowY28 z19,
    fromZ 47 rowZ18 y29,
    fromY 47 rowY32 z15,
    fromZ 47 rowZ13 y34,
    fromY 47 rowY36 z11,
    fromZ 47 rowZ8 y39,
    fromY 47 rowY44 z3,
    fromZ 47 rowZ2 y45,
    fromZ 47 rowZ0 y47,
    fromZ 47 rowZ125 y50,
    fromY 47 rowY52 z123,
    fromZ 47 rowZ120 y55,
    fromY 47 rowY60 z115,
    fromZ 47 rowZ114 y61,
    fromZ 47 rowZ109 y66,
    fromY 47 rowY68 z107,
    fromZ 47 rowZ106 y69,
    fromZ 47 rowZ104 y71,
    fromY 47 rowY76 z99,
    fromZ 47 rowZ98 y77,
    fromZ 47 rowZ93 y82,
    fromY 47 rowY84 z91,
    fromZ 47 rowZ88 y87,
    fromZ 47 rowZ85 y90,
    fromY 47 rowY92 z83,
    fromZ 47 rowZ82 y93,
    fromY 47 rowY96 z79,
    fromZ 47 rowZ77 y98,
    fromY 47 rowY100 z75,
    fromZ 47 rowZ72 y103,
    fromY 47 rowY108 z67,
    fromZ 47 rowZ66 y109,
    fromZ 47 rowZ64 y111,
    fromZ 47 rowZ61 y114,
    fromY 47 rowY116 z59,
    fromZ 47 rowZ56 y119,
    fromY 47 rowY124 z51,
    fromZ 47 rowZ50 y125] : List (Strip pairRep 47))
private def pairs51_1 := ([
    fromY 51 rowY0 z51,
    fromZ 51 rowZ50 y1,
    fromY 51 rowY4 z47,
    fromZ 51 rowZ45 y6,
    fromZ 51 rowZ42 y9,
    fromZ 51 rowZ40 y11,
    fromY 51 rowY12 z39,
    fromZ 51 rowZ34 y17,
    fromY 51 rowY20 z31,
    fromZ 51 rowZ29 y22,
    fromZ 51 rowZ24 y27,
    fromY 51 rowY28 z23,
    fromZ 51 rowZ21 y30,
    fromY 51 rowY32 z19,
    fromZ 51 rowZ18 y33,
    fromY 51 rowY36 z15,
    fromZ 51 rowZ13 y38,
    fromZ 51 rowZ8 y43,
    fromY 51 rowY44 z7,
    fromZ 51 rowZ2 y49,
    fromZ 51 rowZ0 y51,
    fromY 51 rowY52 z127,
    fromZ 51 rowZ125 y54,
    fromZ 51 rowZ120 y59,
    fromY 51 rowY60 z119,
    fromZ 51 rowZ114 y65,
    fromY 51 rowY68 z111,
    fromZ 51 rowZ109 y70,
    fromZ 51 rowZ106 y73,
    fromZ 51 rowZ104 y75,
    fromY 51 rowY76 z103,
    fromZ 51 rowZ98 y81,
    fromY 51 rowY84 z95,
    fromZ 51 rowZ93 y86,
    fromZ 51 rowZ88 y91,
    fromY 51 rowY92 z87,
    fromZ 51 rowZ85 y94,
    fromY 51 rowY96 z83,
    fromZ 51 rowZ82 y97,
    fromY 51 rowY100 z79,
    fromZ 51 rowZ77 y102,
    fromZ 51 rowZ72 y107,
    fromY 51 rowY108 z71,
    fromZ 51 rowZ66 y113,
    fromZ 51 rowZ64 y115,
    fromY 51 rowY116 z63,
    fromZ 51 rowZ61 y118,
    fromZ 51 rowZ56 y123,
    fromY 51 rowY124 z55] : List (Strip pairRep 51))
private def pairs55_1 := ([
    fromY 55 rowY0 z55,
    fromY 55 rowY4 z51,
    fromZ 55 rowZ50 y5,
    fromZ 55 rowZ45 y10,
    fromY 55 rowY12 z43,
    fromZ 55 rowZ42 y13,
    fromZ 55 rowZ40 y15,
    fromY 55 rowY20 z35,
    fromZ 55 rowZ34 y21,
    fromZ 55 rowZ29 y26,
    fromY 55 rowY28 z27,
    fromZ 55 rowZ24 y31,
    fromY 55 rowY32 z23,
    fromZ 55 rowZ21 y34,
    fromY 55 rowY36 z19,
    fromZ 55 rowZ18 y37,
    fromZ 55 rowZ13 y42,
    fromY 55 rowY44 z11,
    fromZ 55 rowZ8 y47,
    fromY 55 rowY52 z3,
    fromZ 55 rowZ2 y53,
    fromZ 55 rowZ0 y55,
    fromZ 55 rowZ125 y58,
    fromY 55 rowY60 z123,
    fromZ 55 rowZ120 y63,
    fromY 55 rowY68 z115,
    fromZ 55 rowZ114 y69,
    fromZ 55 rowZ109 y74,
    fromY 55 rowY76 z107,
    fromZ 55 rowZ106 y77,
    fromZ 55 rowZ104 y79,
    fromY 55 rowY84 z99,
    fromZ 55 rowZ98 y85,
    fromZ 55 rowZ93 y90,
    fromY 55 rowY92 z91,
    fromZ 55 rowZ88 y95,
    fromY 55 rowY96 z87,
    fromZ 55 rowZ85 y98,
    fromY 55 rowY100 z83,
    fromZ 55 rowZ82 y101,
    fromZ 55 rowZ77 y106,
    fromY 55 rowY108 z75,
    fromZ 55 rowZ72 y111,
    fromY 55 rowY116 z67,
    fromZ 55 rowZ66 y117,
    fromZ 55 rowZ64 y119,
    fromZ 55 rowZ61 y122,
    fromY 55 rowY124 z59,
    fromZ 55 rowZ56 y127] : List (Strip pairRep 55))
private def pairs59_1 := ([
    fromY 59 rowY0 z59,
    fromZ 59 rowZ56 y3,
    fromY 59 rowY4 z55,
    fromZ 59 rowZ50 y9,
    fromY 59 rowY12 z47,
    fromZ 59 rowZ45 y14,
    fromZ 59 rowZ42 y17,
    fromZ 59 rowZ40 y19,
    fromY 59 rowY20 z39,
    fromZ 59 rowZ34 y25,
    fromY 59 rowY28 z31,
    fromZ 59 rowZ29 y30,
    fromY 59 rowY32 z27,
    fromZ 59 rowZ24 y35,
    fromY 59 rowY36 z23,
    fromZ 59 rowZ21 y38,
    fromZ 59 rowZ18 y41,
    fromY 59 rowY44 z15,
    fromZ 59 rowZ13 y46,
    fromZ 59 rowZ8 y51,
    fromY 59 rowY52 z7,
    fromZ 59 rowZ2 y57,
    fromZ 59 rowZ0 y59,
    fromY 59 rowY60 z127,
    fromZ 59 rowZ125 y62,
    fromZ 59 rowZ120 y67,
    fromY 59 rowY68 z119,
    fromZ 59 rowZ114 y73,
    fromY 59 rowY76 z111,
    fromZ 59 rowZ109 y78,
    fromZ 59 rowZ106 y81,
    fromZ 59 rowZ104 y83,
    fromY 59 rowY84 z103,
    fromZ 59 rowZ98 y89,
    fromY 59 rowY92 z95,
    fromZ 59 rowZ93 y94,
    fromY 59 rowY96 z91,
    fromZ 59 rowZ88 y99,
    fromY 59 rowY100 z87,
    fromZ 59 rowZ85 y102,
    fromZ 59 rowZ82 y105,
    fromY 59 rowY108 z79,
    fromZ 59 rowZ77 y110,
    fromZ 59 rowZ72 y115,
    fromY 59 rowY116 z71,
    fromZ 59 rowZ66 y121,
    fromZ 59 rowZ64 y123,
    fromY 59 rowY124 z63,
    fromZ 59 rowZ61 y126] : List (Strip pairRep 59))
private def pairs63_1 := ([
    fromY 63 rowY0 z63,
    fromZ 63 rowZ61 y2,
    fromY 63 rowY4 z59,
    fromZ 63 rowZ56 y7,
    fromY 63 rowY12 z51,
    fromZ 63 rowZ50 y13,
    fromZ 63 rowZ45 y18,
    fromY 63 rowY20 z43,
    fromZ 63 rowZ42 y21,
    fromZ 63 rowZ40 y23,
    fromY 63 rowY28 z35,
    fromZ 63 rowZ34 y29,
    fromY 63 rowY32 z31,
    fromZ 63 rowZ29 y34,
    fromY 63 rowY36 z27,
    fromZ 63 rowZ24 y39,
    fromZ 63 rowZ21 y42,
    fromY 63 rowY44 z19,
    fromZ 63 rowZ18 y45,
    fromZ 63 rowZ13 y50,
    fromY 63 rowY52 z11,
    fromZ 63 rowZ8 y55,
    fromY 63 rowY60 z3,
    fromZ 63 rowZ2 y61,
    fromZ 63 rowZ0 y63,
    fromZ 63 rowZ125 y66,
    fromY 63 rowY68 z123,
    fromZ 63 rowZ120 y71,
    fromY 63 rowY76 z115,
    fromZ 63 rowZ114 y77,
    fromZ 63 rowZ109 y82,
    fromY 63 rowY84 z107,
    fromZ 63 rowZ106 y85,
    fromZ 63 rowZ104 y87,
    fromY 63 rowY92 z99,
    fromZ 63 rowZ98 y93,
    fromY 63 rowY96 z95,
    fromZ 63 rowZ93 y98,
    fromY 63 rowY100 z91,
    fromZ 63 rowZ88 y103,
    fromZ 63 rowZ85 y106,
    fromY 63 rowY108 z83,
    fromZ 63 rowZ82 y109,
    fromZ 63 rowZ77 y114,
    fromY 63 rowY116 z75,
    fromZ 63 rowZ72 y119,
    fromY 63 rowY124 z67,
    fromZ 63 rowZ66 y125,
    fromZ 63 rowZ64 y127] : List (Strip pairRep 63))
private def pairs67_1 := ([
    fromY 67 rowY0 z67,
    fromZ 67 rowZ66 y1,
    fromZ 67 rowZ64 y3,
    fromY 67 rowY4 z63,
    fromZ 67 rowZ61 y6,
    fromZ 67 rowZ56 y11,
    fromY 67 rowY12 z55,
    fromZ 67 rowZ50 y17,
    fromY 67 rowY20 z47,
    fromZ 67 rowZ45 y22,
    fromZ 67 rowZ42 y25,
    fromZ 67 rowZ40 y27,
    fromY 67 rowY28 z39,
    fromY 67 rowY32 z35,
    fromZ 67 rowZ34 y33,
    fromY 67 rowY36 z31,
    fromZ 67 rowZ29 y38,
    fromZ 67 rowZ24 y43,
    fromY 67 rowY44 z23,
    fromZ 67 rowZ21 y46,
    fromZ 67 rowZ18 y49,
    fromY 67 rowY52 z15,
    fromZ 67 rowZ13 y54,
    fromZ 67 rowZ8 y59,
    fromY 67 rowY60 z7,
    fromZ 67 rowZ2 y65,
    fromZ 67 rowZ0 y67,
    fromY 67 rowY68 z127,
    fromZ 67 rowZ125 y70,
    fromZ 67 rowZ120 y75,
    fromY 67 rowY76 z119,
    fromZ 67 rowZ114 y81,
    fromY 67 rowY84 z111,
    fromZ 67 rowZ109 y86,
    fromZ 67 rowZ106 y89,
    fromZ 67 rowZ104 y91,
    fromY 67 rowY92 z103,
    fromY 67 rowY96 z99,
    fromZ 67 rowZ98 y97,
    fromY 67 rowY100 z95,
    fromZ 67 rowZ93 y102,
    fromZ 67 rowZ88 y107,
    fromY 67 rowY108 z87,
    fromZ 67 rowZ85 y110,
    fromZ 67 rowZ82 y113,
    fromY 67 rowY116 z79,
    fromZ 67 rowZ77 y118,
    fromZ 67 rowZ72 y123,
    fromY 67 rowY124 z71] : List (Strip pairRep 67))
private def pairs71_1 := ([
    fromY 71 rowY0 z71,
    fromY 71 rowY4 z67,
    fromZ 71 rowZ66 y5,
    fromZ 71 rowZ64 y7,
    fromZ 71 rowZ61 y10,
    fromY 71 rowY12 z59,
    fromZ 71 rowZ56 y15,
    fromY 71 rowY20 z51,
    fromZ 71 rowZ50 y21,
    fromZ 71 rowZ45 y26,
    fromY 71 rowY28 z43,
    fromZ 71 rowZ42 y29,
    fromZ 71 rowZ40 y31,
    fromY 71 rowY32 z39,
    fromY 71 rowY36 z35,
    fromZ 71 rowZ34 y37,
    fromZ 71 rowZ29 y42,
    fromY 71 rowY44 z27,
    fromZ 71 rowZ24 y47,
    fromZ 71 rowZ21 y50,
    fromY 71 rowY52 z19,
    fromZ 71 rowZ18 y53,
    fromZ 71 rowZ13 y58,
    fromY 71 rowY60 z11,
    fromZ 71 rowZ8 y63,
    fromY 71 rowY68 z3,
    fromZ 71 rowZ2 y69,
    fromZ 71 rowZ0 y71,
    fromZ 71 rowZ125 y74,
    fromY 71 rowY76 z123,
    fromZ 71 rowZ120 y79,
    fromY 71 rowY84 z115,
    fromZ 71 rowZ114 y85,
    fromZ 71 rowZ109 y90,
    fromY 71 rowY92 z107,
    fromZ 71 rowZ106 y93,
    fromZ 71 rowZ104 y95,
    fromY 71 rowY96 z103,
    fromY 71 rowY100 z99,
    fromZ 71 rowZ98 y101,
    fromZ 71 rowZ93 y106,
    fromY 71 rowY108 z91,
    fromZ 71 rowZ88 y111,
    fromZ 71 rowZ85 y114,
    fromY 71 rowY116 z83,
    fromZ 71 rowZ82 y117,
    fromZ 71 rowZ77 y122,
    fromY 71 rowY124 z75,
    fromZ 71 rowZ72 y127] : List (Strip pairRep 71))
private def pairs75_1 := ([
    fromY 75 rowY0 z75,
    fromZ 75 rowZ72 y3,
    fromY 75 rowY4 z71,
    fromZ 75 rowZ66 y9,
    fromZ 75 rowZ64 y11,
    fromY 75 rowY12 z63,
    fromZ 75 rowZ61 y14,
    fromZ 75 rowZ56 y19,
    fromY 75 rowY20 z55,
    fromZ 75 rowZ50 y25,
    fromY 75 rowY28 z47,
    fromZ 75 rowZ45 y30,
    fromY 75 rowY32 z43,
    fromZ 75 rowZ42 y33,
    fromZ 75 rowZ40 y35,
    fromY 75 rowY36 z39,
    fromZ 75 rowZ34 y41,
    fromY 75 rowY44 z31,
    fromZ 75 rowZ29 y46,
    fromZ 75 rowZ24 y51,
    fromY 75 rowY52 z23,
    fromZ 75 rowZ21 y54,
    fromZ 75 rowZ18 y57,
    fromY 75 rowY60 z15,
    fromZ 75 rowZ13 y62,
    fromZ 75 rowZ8 y67,
    fromY 75 rowY68 z7,
    fromZ 75 rowZ2 y73,
    fromZ 75 rowZ0 y75,
    fromY 75 rowY76 z127,
    fromZ 75 rowZ125 y78,
    fromZ 75 rowZ120 y83,
    fromY 75 rowY84 z119,
    fromZ 75 rowZ114 y89,
    fromY 75 rowY92 z111,
    fromZ 75 rowZ109 y94,
    fromY 75 rowY96 z107,
    fromZ 75 rowZ106 y97,
    fromZ 75 rowZ104 y99,
    fromY 75 rowY100 z103,
    fromZ 75 rowZ98 y105,
    fromY 75 rowY108 z95,
    fromZ 75 rowZ93 y110,
    fromZ 75 rowZ88 y115,
    fromY 75 rowY116 z87,
    fromZ 75 rowZ85 y118,
    fromZ 75 rowZ82 y121,
    fromY 75 rowY124 z79,
    fromZ 75 rowZ77 y126] : List (Strip pairRep 75))
private def pairs79_1 := ([
    fromY 79 rowY0 z79,
    fromZ 79 rowZ77 y2,
    fromY 79 rowY4 z75,
    fromZ 79 rowZ72 y7,
    fromY 79 rowY12 z67,
    fromZ 79 rowZ66 y13,
    fromZ 79 rowZ64 y15,
    fromZ 79 rowZ61 y18,
    fromY 79 rowY20 z59,
    fromZ 79 rowZ56 y23,
    fromY 79 rowY28 z51,
    fromZ 79 rowZ50 y29,
    fromY 79 rowY32 z47,
    fromZ 79 rowZ45 y34,
    fromY 79 rowY36 z43,
    fromZ 79 rowZ42 y37,
    fromZ 79 rowZ40 y39,
    fromY 79 rowY44 z35,
    fromZ 79 rowZ34 y45,
    fromZ 79 rowZ29 y50,
    fromY 79 rowY52 z27,
    fromZ 79 rowZ24 y55,
    fromZ 79 rowZ21 y58,
    fromY 79 rowY60 z19,
    fromZ 79 rowZ18 y61,
    fromZ 79 rowZ13 y66,
    fromY 79 rowY68 z11,
    fromZ 79 rowZ8 y71,
    fromY 79 rowY76 z3,
    fromZ 79 rowZ2 y77,
    fromZ 79 rowZ0 y79,
    fromZ 79 rowZ125 y82,
    fromY 79 rowY84 z123,
    fromZ 79 rowZ120 y87,
    fromY 79 rowY92 z115,
    fromZ 79 rowZ114 y93,
    fromY 79 rowY96 z111,
    fromZ 79 rowZ109 y98,
    fromY 79 rowY100 z107,
    fromZ 79 rowZ106 y101,
    fromZ 79 rowZ104 y103,
    fromY 79 rowY108 z99,
    fromZ 79 rowZ98 y109,
    fromZ 79 rowZ93 y114,
    fromY 79 rowY116 z91,
    fromZ 79 rowZ88 y119,
    fromZ 79 rowZ85 y122,
    fromY 79 rowY124 z83,
    fromZ 79 rowZ82 y125] : List (Strip pairRep 79))
private def pairs83_1 := ([
    fromY 83 rowY0 z83,
    fromZ 83 rowZ82 y1,
    fromY 83 rowY4 z79,
    fromZ 83 rowZ77 y6,
    fromZ 83 rowZ72 y11,
    fromY 83 rowY12 z71,
    fromZ 83 rowZ66 y17,
    fromZ 83 rowZ64 y19,
    fromY 83 rowY20 z63,
    fromZ 83 rowZ61 y22,
    fromZ 83 rowZ56 y27,
    fromY 83 rowY28 z55,
    fromY 83 rowY32 z51,
    fromZ 83 rowZ50 y33,
    fromY 83 rowY36 z47,
    fromZ 83 rowZ45 y38,
    fromZ 83 rowZ42 y41,
    fromZ 83 rowZ40 y43,
    fromY 83 rowY44 z39,
    fromZ 83 rowZ34 y49,
    fromY 83 rowY52 z31,
    fromZ 83 rowZ29 y54,
    fromZ 83 rowZ24 y59,
    fromY 83 rowY60 z23,
    fromZ 83 rowZ21 y62,
    fromZ 83 rowZ18 y65,
    fromY 83 rowY68 z15,
    fromZ 83 rowZ13 y70,
    fromZ 83 rowZ8 y75,
    fromY 83 rowY76 z7,
    fromZ 83 rowZ2 y81,
    fromZ 83 rowZ0 y83,
    fromY 83 rowY84 z127,
    fromZ 83 rowZ125 y86,
    fromZ 83 rowZ120 y91,
    fromY 83 rowY92 z119,
    fromY 83 rowY96 z115,
    fromZ 83 rowZ114 y97,
    fromY 83 rowY100 z111,
    fromZ 83 rowZ109 y102,
    fromZ 83 rowZ106 y105,
    fromZ 83 rowZ104 y107,
    fromY 83 rowY108 z103,
    fromZ 83 rowZ98 y113,
    fromY 83 rowY116 z95,
    fromZ 83 rowZ93 y118,
    fromZ 83 rowZ88 y123,
    fromY 83 rowY124 z87,
    fromZ 83 rowZ85 y126] : List (Strip pairRep 83))
private def pairs87_1 := ([
    fromY 87 rowY0 z87,
    fromZ 87 rowZ85 y2,
    fromY 87 rowY4 z83,
    fromZ 87 rowZ82 y5,
    fromZ 87 rowZ77 y10,
    fromY 87 rowY12 z75,
    fromZ 87 rowZ72 y15,
    fromY 87 rowY20 z67,
    fromZ 87 rowZ66 y21,
    fromZ 87 rowZ64 y23,
    fromZ 87 rowZ61 y26,
    fromY 87 rowY28 z59,
    fromZ 87 rowZ56 y31,
    fromY 87 rowY32 z55,
    fromY 87 rowY36 z51,
    fromZ 87 rowZ50 y37,
    fromZ 87 rowZ45 y42,
    fromY 87 rowY44 z43,
    fromZ 87 rowZ42 y45,
    fromZ 87 rowZ40 y47,
    fromY 87 rowY52 z35,
    fromZ 87 rowZ34 y53,
    fromZ 87 rowZ29 y58,
    fromY 87 rowY60 z27,
    fromZ 87 rowZ24 y63,
    fromZ 87 rowZ21 y66,
    fromY 87 rowY68 z19,
    fromZ 87 rowZ18 y69,
    fromZ 87 rowZ13 y74,
    fromY 87 rowY76 z11,
    fromZ 87 rowZ8 y79,
    fromY 87 rowY84 z3,
    fromZ 87 rowZ2 y85,
    fromZ 87 rowZ0 y87,
    fromZ 87 rowZ125 y90,
    fromY 87 rowY92 z123,
    fromZ 87 rowZ120 y95,
    fromY 87 rowY96 z119,
    fromY 87 rowY100 z115,
    fromZ 87 rowZ114 y101,
    fromZ 87 rowZ109 y106,
    fromY 87 rowY108 z107,
    fromZ 87 rowZ106 y109,
    fromZ 87 rowZ104 y111,
    fromY 87 rowY116 z99,
    fromZ 87 rowZ98 y117,
    fromZ 87 rowZ93 y122,
    fromY 87 rowY124 z91,
    fromZ 87 rowZ88 y127] : List (Strip pairRep 87))
private def pairs91_1 := ([
    fromY 91 rowY0 z91,
    fromZ 91 rowZ88 y3,
    fromY 91 rowY4 z87,
    fromZ 91 rowZ85 y6,
    fromZ 91 rowZ82 y9,
    fromY 91 rowY12 z79,
    fromZ 91 rowZ77 y14,
    fromZ 91 rowZ72 y19,
    fromY 91 rowY20 z71,
    fromZ 91 rowZ66 y25,
    fromZ 91 rowZ64 y27,
    fromY 91 rowY28 z63,
    fromZ 91 rowZ61 y30,
    fromY 91 rowY32 z59,
    fromZ 91 rowZ56 y35,
    fromY 91 rowY36 z55,
    fromZ 91 rowZ50 y41,
    fromY 91 rowY44 z47,
    fromZ 91 rowZ45 y46,
    fromZ 91 rowZ42 y49,
    fromZ 91 rowZ40 y51,
    fromY 91 rowY52 z39,
    fromZ 91 rowZ34 y57,
    fromY 91 rowY60 z31,
    fromZ 91 rowZ29 y62,
    fromZ 91 rowZ24 y67,
    fromY 91 rowY68 z23,
    fromZ 91 rowZ21 y70,
    fromZ 91 rowZ18 y73,
    fromY 91 rowY76 z15,
    fromZ 91 rowZ13 y78,
    fromZ 91 rowZ8 y83,
    fromY 91 rowY84 z7,
    fromZ 91 rowZ2 y89,
    fromZ 91 rowZ0 y91,
    fromY 91 rowY92 z127,
    fromZ 91 rowZ125 y94,
    fromY 91 rowY96 z123,
    fromZ 91 rowZ120 y99,
    fromY 91 rowY100 z119,
    fromZ 91 rowZ114 y105,
    fromY 91 rowY108 z111,
    fromZ 91 rowZ109 y110,
    fromZ 91 rowZ106 y113,
    fromZ 91 rowZ104 y115,
    fromY 91 rowY116 z103,
    fromZ 91 rowZ98 y121,
    fromY 91 rowY124 z95,
    fromZ 91 rowZ93 y126] : List (Strip pairRep 91))
private def pairs95_1 := ([
    fromY 95 rowY0 z95,
    fromZ 95 rowZ93 y2,
    fromY 95 rowY4 z91,
    fromZ 95 rowZ88 y7,
    fromZ 95 rowZ85 y10,
    fromY 95 rowY12 z83,
    fromZ 95 rowZ82 y13,
    fromZ 95 rowZ77 y18,
    fromY 95 rowY20 z75,
    fromZ 95 rowZ72 y23,
    fromY 95 rowY28 z67,
    fromZ 95 rowZ66 y29,
    fromZ 95 rowZ64 y31,
    fromY 95 rowY32 z63,
    fromZ 95 rowZ61 y34,
    fromY 95 rowY36 z59,
    fromZ 95 rowZ56 y39,
    fromY 95 rowY44 z51,
    fromZ 95 rowZ50 y45,
    fromZ 95 rowZ45 y50,
    fromY 95 rowY52 z43,
    fromZ 95 rowZ42 y53,
    fromZ 95 rowZ40 y55,
    fromY 95 rowY60 z35,
    fromZ 95 rowZ34 y61,
    fromZ 95 rowZ29 y66,
    fromY 95 rowY68 z27,
    fromZ 95 rowZ24 y71,
    fromZ 95 rowZ21 y74,
    fromY 95 rowY76 z19,
    fromZ 95 rowZ18 y77,
    fromZ 95 rowZ13 y82,
    fromY 95 rowY84 z11,
    fromZ 95 rowZ8 y87,
    fromY 95 rowY92 z3,
    fromZ 95 rowZ2 y93,
    fromZ 95 rowZ0 y95,
    fromY 95 rowY96 z127,
    fromZ 95 rowZ125 y98,
    fromY 95 rowY100 z123,
    fromZ 95 rowZ120 y103,
    fromY 95 rowY108 z115,
    fromZ 95 rowZ114 y109,
    fromZ 95 rowZ109 y114,
    fromY 95 rowY116 z107,
    fromZ 95 rowZ106 y117,
    fromZ 95 rowZ104 y119,
    fromY 95 rowY124 z99,
    fromZ 95 rowZ98 y125] : List (Strip pairRep 95))
private def pairs99_1 := ([
    fromY 99 rowY0 z99,
    fromZ 99 rowZ98 y1,
    fromY 99 rowY4 z95,
    fromZ 99 rowZ93 y6,
    fromZ 99 rowZ88 y11,
    fromY 99 rowY12 z87,
    fromZ 99 rowZ85 y14,
    fromZ 99 rowZ82 y17,
    fromY 99 rowY20 z79,
    fromZ 99 rowZ77 y22,
    fromZ 99 rowZ72 y27,
    fromY 99 rowY28 z71,
    fromY 99 rowY32 z67,
    fromZ 99 rowZ66 y33,
    fromZ 99 rowZ64 y35,
    fromY 99 rowY36 z63,
    fromZ 99 rowZ61 y38,
    fromZ 99 rowZ56 y43,
    fromY 99 rowY44 z55,
    fromZ 99 rowZ50 y49,
    fromY 99 rowY52 z47,
    fromZ 99 rowZ45 y54,
    fromZ 99 rowZ42 y57,
    fromZ 99 rowZ40 y59,
    fromY 99 rowY60 z39,
    fromZ 99 rowZ34 y65,
    fromY 99 rowY68 z31,
    fromZ 99 rowZ29 y70,
    fromZ 99 rowZ24 y75,
    fromY 99 rowY76 z23,
    fromZ 99 rowZ21 y78,
    fromZ 99 rowZ18 y81,
    fromY 99 rowY84 z15,
    fromZ 99 rowZ13 y86,
    fromZ 99 rowZ8 y91,
    fromY 99 rowY92 z7,
    fromY 99 rowY96 z3,
    fromZ 99 rowZ2 y97,
    fromZ 99 rowZ0 y99,
    fromY 99 rowY100 z127,
    fromZ 99 rowZ125 y102,
    fromZ 99 rowZ120 y107,
    fromY 99 rowY108 z119,
    fromZ 99 rowZ114 y113,
    fromY 99 rowY116 z111,
    fromZ 99 rowZ109 y118,
    fromZ 99 rowZ106 y121,
    fromZ 99 rowZ104 y123,
    fromY 99 rowY124 z103] : List (Strip pairRep 99))
private def pairs103_1 := ([
    fromY 103 rowY0 z103,
    fromY 103 rowY4 z99,
    fromZ 103 rowZ98 y5,
    fromZ 103 rowZ93 y10,
    fromY 103 rowY12 z91,
    fromZ 103 rowZ88 y15,
    fromZ 103 rowZ85 y18,
    fromY 103 rowY20 z83,
    fromZ 103 rowZ82 y21,
    fromZ 103 rowZ77 y26,
    fromY 103 rowY28 z75,
    fromZ 103 rowZ72 y31,
    fromY 103 rowY32 z71,
    fromY 103 rowY36 z67,
    fromZ 103 rowZ66 y37,
    fromZ 103 rowZ64 y39,
    fromZ 103 rowZ61 y42,
    fromY 103 rowY44 z59,
    fromZ 103 rowZ56 y47,
    fromY 103 rowY52 z51,
    fromZ 103 rowZ50 y53,
    fromZ 103 rowZ45 y58,
    fromY 103 rowY60 z43,
    fromZ 103 rowZ42 y61,
    fromZ 103 rowZ40 y63,
    fromY 103 rowY68 z35,
    fromZ 103 rowZ34 y69,
    fromZ 103 rowZ29 y74,
    fromY 103 rowY76 z27,
    fromZ 103 rowZ24 y79,
    fromZ 103 rowZ21 y82,
    fromY 103 rowY84 z19,
    fromZ 103 rowZ18 y85,
    fromZ 103 rowZ13 y90,
    fromY 103 rowY92 z11,
    fromZ 103 rowZ8 y95,
    fromY 103 rowY96 z7,
    fromY 103 rowY100 z3,
    fromZ 103 rowZ2 y101,
    fromZ 103 rowZ0 y103,
    fromZ 103 rowZ125 y106,
    fromY 103 rowY108 z123,
    fromZ 103 rowZ120 y111,
    fromY 103 rowY116 z115,
    fromZ 103 rowZ114 y117,
    fromZ 103 rowZ109 y122,
    fromY 103 rowY124 z107,
    fromZ 103 rowZ106 y125,
    fromZ 103 rowZ104 y127] : List (Strip pairRep 103))
private def pairs107_1 := ([
    fromY 107 rowY0 z107,
    fromZ 107 rowZ106 y1,
    fromZ 107 rowZ104 y3,
    fromY 107 rowY4 z103,
    fromZ 107 rowZ98 y9,
    fromY 107 rowY12 z95,
    fromZ 107 rowZ93 y14,
    fromZ 107 rowZ88 y19,
    fromY 107 rowY20 z87,
    fromZ 107 rowZ85 y22,
    fromZ 107 rowZ82 y25,
    fromY 107 rowY28 z79,
    fromZ 107 rowZ77 y30,
    fromY 107 rowY32 z75,
    fromZ 107 rowZ72 y35,
    fromY 107 rowY36 z71,
    fromZ 107 rowZ66 y41,
    fromZ 107 rowZ64 y43,
    fromY 107 rowY44 z63,
    fromZ 107 rowZ61 y46,
    fromZ 107 rowZ56 y51,
    fromY 107 rowY52 z55,
    fromZ 107 rowZ50 y57,
    fromY 107 rowY60 z47,
    fromZ 107 rowZ45 y62,
    fromZ 107 rowZ42 y65,
    fromZ 107 rowZ40 y67,
    fromY 107 rowY68 z39,
    fromZ 107 rowZ34 y73,
    fromY 107 rowY76 z31,
    fromZ 107 rowZ29 y78,
    fromZ 107 rowZ24 y83,
    fromY 107 rowY84 z23,
    fromZ 107 rowZ21 y86,
    fromZ 107 rowZ18 y89,
    fromY 107 rowY92 z15,
    fromZ 107 rowZ13 y94,
    fromY 107 rowY96 z11,
    fromZ 107 rowZ8 y99,
    fromY 107 rowY100 z7,
    fromZ 107 rowZ2 y105,
    fromZ 107 rowZ0 y107,
    fromY 107 rowY108 z127,
    fromZ 107 rowZ125 y110,
    fromZ 107 rowZ120 y115,
    fromY 107 rowY116 z119,
    fromZ 107 rowZ114 y121,
    fromY 107 rowY124 z111,
    fromZ 107 rowZ109 y126] : List (Strip pairRep 107))
private def pairs111_1 := ([
    fromY 111 rowY0 z111,
    fromZ 111 rowZ109 y2,
    fromY 111 rowY4 z107,
    fromZ 111 rowZ106 y5,
    fromZ 111 rowZ104 y7,
    fromY 111 rowY12 z99,
    fromZ 111 rowZ98 y13,
    fromZ 111 rowZ93 y18,
    fromY 111 rowY20 z91,
    fromZ 111 rowZ88 y23,
    fromZ 111 rowZ85 y26,
    fromY 111 rowY28 z83,
    fromZ 111 rowZ82 y29,
    fromY 111 rowY32 z79,
    fromZ 111 rowZ77 y34,
    fromY 111 rowY36 z75,
    fromZ 111 rowZ72 y39,
    fromY 111 rowY44 z67,
    fromZ 111 rowZ66 y45,
    fromZ 111 rowZ64 y47,
    fromZ 111 rowZ61 y50,
    fromY 111 rowY52 z59,
    fromZ 111 rowZ56 y55,
    fromY 111 rowY60 z51,
    fromZ 111 rowZ50 y61,
    fromZ 111 rowZ45 y66,
    fromY 111 rowY68 z43,
    fromZ 111 rowZ42 y69,
    fromZ 111 rowZ40 y71,
    fromY 111 rowY76 z35,
    fromZ 111 rowZ34 y77,
    fromZ 111 rowZ29 y82,
    fromY 111 rowY84 z27,
    fromZ 111 rowZ24 y87,
    fromZ 111 rowZ21 y90,
    fromY 111 rowY92 z19,
    fromZ 111 rowZ18 y93,
    fromY 111 rowY96 z15,
    fromZ 111 rowZ13 y98,
    fromY 111 rowY100 z11,
    fromZ 111 rowZ8 y103,
    fromY 111 rowY108 z3,
    fromZ 111 rowZ2 y109,
    fromZ 111 rowZ0 y111,
    fromZ 111 rowZ125 y114,
    fromY 111 rowY116 z123,
    fromZ 111 rowZ120 y119,
    fromY 111 rowY124 z115,
    fromZ 111 rowZ114 y125] : List (Strip pairRep 111))
private def pairs115_1 := ([
    fromY 115 rowY0 z115,
    fromZ 115 rowZ114 y1,
    fromY 115 rowY4 z111,
    fromZ 115 rowZ109 y6,
    fromZ 115 rowZ106 y9,
    fromZ 115 rowZ104 y11,
    fromY 115 rowY12 z103,
    fromZ 115 rowZ98 y17,
    fromY 115 rowY20 z95,
    fromZ 115 rowZ93 y22,
    fromZ 115 rowZ88 y27,
    fromY 115 rowY28 z87,
    fromZ 115 rowZ85 y30,
    fromY 115 rowY32 z83,
    fromZ 115 rowZ82 y33,
    fromY 115 rowY36 z79,
    fromZ 115 rowZ77 y38,
    fromZ 115 rowZ72 y43,
    fromY 115 rowY44 z71,
    fromZ 115 rowZ66 y49,
    fromZ 115 rowZ64 y51,
    fromY 115 rowY52 z63,
    fromZ 115 rowZ61 y54,
    fromZ 115 rowZ56 y59,
    fromY 115 rowY60 z55,
    fromZ 115 rowZ50 y65,
    fromY 115 rowY68 z47,
    fromZ 115 rowZ45 y70,
    fromZ 115 rowZ42 y73,
    fromZ 115 rowZ40 y75,
    fromY 115 rowY76 z39,
    fromZ 115 rowZ34 y81,
    fromY 115 rowY84 z31,
    fromZ 115 rowZ29 y86,
    fromZ 115 rowZ24 y91,
    fromY 115 rowY92 z23,
    fromZ 115 rowZ21 y94,
    fromY 115 rowY96 z19,
    fromZ 115 rowZ18 y97,
    fromY 115 rowY100 z15,
    fromZ 115 rowZ13 y102,
    fromZ 115 rowZ8 y107,
    fromY 115 rowY108 z7,
    fromZ 115 rowZ2 y113,
    fromZ 115 rowZ0 y115,
    fromY 115 rowY116 z127,
    fromZ 115 rowZ125 y118,
    fromZ 115 rowZ120 y123,
    fromY 115 rowY124 z119] : List (Strip pairRep 115))
private def pairs119_1 := ([
    fromY 119 rowY0 z119,
    fromY 119 rowY4 z115,
    fromZ 119 rowZ114 y5,
    fromZ 119 rowZ109 y10,
    fromY 119 rowY12 z107,
    fromZ 119 rowZ106 y13,
    fromZ 119 rowZ104 y15,
    fromY 119 rowY20 z99,
    fromZ 119 rowZ98 y21,
    fromZ 119 rowZ93 y26,
    fromY 119 rowY28 z91,
    fromZ 119 rowZ88 y31,
    fromY 119 rowY32 z87,
    fromZ 119 rowZ85 y34,
    fromY 119 rowY36 z83,
    fromZ 119 rowZ82 y37,
    fromZ 119 rowZ77 y42,
    fromY 119 rowY44 z75,
    fromZ 119 rowZ72 y47,
    fromY 119 rowY52 z67,
    fromZ 119 rowZ66 y53,
    fromZ 119 rowZ64 y55,
    fromZ 119 rowZ61 y58,
    fromY 119 rowY60 z59,
    fromZ 119 rowZ56 y63,
    fromY 119 rowY68 z51,
    fromZ 119 rowZ50 y69,
    fromZ 119 rowZ45 y74,
    fromY 119 rowY76 z43,
    fromZ 119 rowZ42 y77,
    fromZ 119 rowZ40 y79,
    fromY 119 rowY84 z35,
    fromZ 119 rowZ34 y85,
    fromZ 119 rowZ29 y90,
    fromY 119 rowY92 z27,
    fromZ 119 rowZ24 y95,
    fromY 119 rowY96 z23,
    fromZ 119 rowZ21 y98,
    fromY 119 rowY100 z19,
    fromZ 119 rowZ18 y101,
    fromZ 119 rowZ13 y106,
    fromY 119 rowY108 z11,
    fromZ 119 rowZ8 y111,
    fromY 119 rowY116 z3,
    fromZ 119 rowZ2 y117,
    fromZ 119 rowZ0 y119,
    fromZ 119 rowZ125 y122,
    fromY 119 rowY124 z123,
    fromZ 119 rowZ120 y127] : List (Strip pairRep 119))
private def pairs123_1 := ([
    fromY 123 rowY0 z123,
    fromZ 123 rowZ120 y3,
    fromY 123 rowY4 z119,
    fromZ 123 rowZ114 y9,
    fromY 123 rowY12 z111,
    fromZ 123 rowZ109 y14,
    fromZ 123 rowZ106 y17,
    fromZ 123 rowZ104 y19,
    fromY 123 rowY20 z103,
    fromZ 123 rowZ98 y25,
    fromY 123 rowY28 z95,
    fromZ 123 rowZ93 y30,
    fromY 123 rowY32 z91,
    fromZ 123 rowZ88 y35,
    fromY 123 rowY36 z87,
    fromZ 123 rowZ85 y38,
    fromZ 123 rowZ82 y41,
    fromY 123 rowY44 z79,
    fromZ 123 rowZ77 y46,
    fromZ 123 rowZ72 y51,
    fromY 123 rowY52 z71,
    fromZ 123 rowZ66 y57,
    fromZ 123 rowZ64 y59,
    fromY 123 rowY60 z63,
    fromZ 123 rowZ61 y62,
    fromZ 123 rowZ56 y67,
    fromY 123 rowY68 z55,
    fromZ 123 rowZ50 y73,
    fromY 123 rowY76 z47,
    fromZ 123 rowZ45 y78,
    fromZ 123 rowZ42 y81,
    fromZ 123 rowZ40 y83,
    fromY 123 rowY84 z39,
    fromZ 123 rowZ34 y89,
    fromY 123 rowY92 z31,
    fromZ 123 rowZ29 y94,
    fromY 123 rowY96 z27,
    fromZ 123 rowZ24 y99,
    fromY 123 rowY100 z23,
    fromZ 123 rowZ21 y102,
    fromZ 123 rowZ18 y105,
    fromY 123 rowY108 z15,
    fromZ 123 rowZ13 y110,
    fromZ 123 rowZ8 y115,
    fromY 123 rowY116 z7,
    fromZ 123 rowZ2 y121,
    fromZ 123 rowZ0 y123,
    fromY 123 rowY124 z127,
    fromZ 123 rowZ125 y126] : List (Strip pairRep 123))
private def pairs127_1 := ([
    fromY 127 rowY0 z127,
    fromZ 127 rowZ125 y2,
    fromY 127 rowY4 z123,
    fromZ 127 rowZ120 y7,
    fromY 127 rowY12 z115,
    fromZ 127 rowZ114 y13,
    fromZ 127 rowZ109 y18,
    fromY 127 rowY20 z107,
    fromZ 127 rowZ106 y21,
    fromZ 127 rowZ104 y23,
    fromY 127 rowY28 z99,
    fromZ 127 rowZ98 y29,
    fromY 127 rowY32 z95,
    fromZ 127 rowZ93 y34,
    fromY 127 rowY36 z91,
    fromZ 127 rowZ88 y39,
    fromZ 127 rowZ85 y42,
    fromY 127 rowY44 z83,
    fromZ 127 rowZ82 y45,
    fromZ 127 rowZ77 y50,
    fromY 127 rowY52 z75,
    fromZ 127 rowZ72 y55,
    fromY 127 rowY60 z67,
    fromZ 127 rowZ66 y61,
    fromZ 127 rowZ64 y63,
    fromZ 127 rowZ61 y66,
    fromY 127 rowY68 z59,
    fromZ 127 rowZ56 y71,
    fromY 127 rowY76 z51,
    fromZ 127 rowZ50 y77,
    fromZ 127 rowZ45 y82,
    fromY 127 rowY84 z43,
    fromZ 127 rowZ42 y85,
    fromZ 127 rowZ40 y87,
    fromY 127 rowY92 z35,
    fromZ 127 rowZ34 y93,
    fromY 127 rowY96 z31,
    fromZ 127 rowZ29 y98,
    fromY 127 rowY100 z27,
    fromZ 127 rowZ24 y103,
    fromZ 127 rowZ21 y106,
    fromY 127 rowY108 z19,
    fromZ 127 rowZ18 y109,
    fromZ 127 rowZ13 y114,
    fromY 127 rowY116 z11,
    fromZ 127 rowZ8 y119,
    fromY 127 rowY124 z3,
    fromZ 127 rowZ2 y125,
    fromZ 127 rowZ0 y127] : List (Strip pairRep 127))
private def rows3 := ([
    shiftX 3 pairs3_1 0x3e77bef5de7bc777eeddd7ba773ee5dc7b876fedddb7b676bed5da7b4767ecdd97b2763ec5d87b075febdd77ae75beb5d67ac757eadd57aa753ea5d47a874fe9dd37a674be95d27a4747e8dd17a2743e85d07a073fe7dcf79e73be75ce79c737e6dcd79a733e65cc79872fe5dcb79672be55ca794727e4dc9792723e45c879071fe3dc778e71be35c678c717e2dc578a713e25c478870fe1dc378670be15c2784707e0dc1782703e05c07807,
    shiftX 3 pairs123_0 0x7c2f05d0b816c2d0590b015c2b0550a814c290510a013c2704d09812c2504909011c2304508810c210410801,
    shiftX 3 pairs107_0 0xf55dab956ead559ab155eab555aa954ea9551aa153ea754da9952ea5549a9151ea3545a8950ea1541a815,
    shiftX 3 pairs91_0 0xf65dcb996f2d659cb195f2b655ca994f29651ca193f2764dc9992f25649c9191f23645c8990f21641c819,
    shiftX 3 pairs75_0 0xf35d6b8d6dad3596b0d5dab3556a8d4da93516a0d3da734d698d2da5349690d1da3345688d0da1341680d,
    shiftX 3 pairs67_1 0x3e37b6f4de5bc3776ecdd5ba3736e4dc5b836f6dcdb5b636b6d4da5b43676ccd95b23636c4d85b035f6bcd75ae35b6b4d65ac3576acd55aa3536a4d45a834f69cd35a634b694d25a434768cd15a2343684d05a033f67ccf59e33b674ce59c33766ccd59a333664cc59832f65ccb59632b654ca59432764cc9592323644c859031f63cc758e31b634c658c31762cc558a313624c458830f61cc358630b614c258430760cc1582303604c05803,
    shiftX 3 pairs59_0 0xf45d8b916e2d4598b115e2b4558a914e294518a113e2744d89912e2544989111e2344588910e214418811,
    shiftX 3 pairs43_0 0x7caf15d2b856cad1592b055cab1552a854ca91512a053ca714d29852ca514929051ca314528850ca11412805,
    shiftX 3 pairs27_0 0xf25d4b896d2d2594b095d2b2554a894d292514a093d2724d49892d2524949091d2324548890d212414809,
    shiftX 3 pairs11_0 0xf75deb9d6fad759eb1d5fab755ea9d4fa9751ea1d3fa774de99d2fa5749e91d1fa3745e89d0fa1741e81d] : List (Strip sumRep 3))
private def rows7 := ([
    shiftX 7 pairs7_1 0x3e77bef5de7bc777eeddd7ba773ee5dc7b876fedddb7b676bed5da7b4767ecdd97b2763ec5d87b075febdd77ae75beb5d67ac757eadd57aa753ea5d47a874fe9dd37a674be95d27a4747e8dd17a2743e85d07a073fe7dcf79e73be75ce79c737e6dcd79a733e65cc79872fe5dcb79672be55ca794727e4dc9792723e45c879071fe3dc778e71be35c678c717e2dc578a713e25c478870fe1dc378670be15c2784707e0dc1782703e05c07807,
    shiftX 7 pairs127_0 0x7c2f05d0b816c2d0590b015c2b0550a814c290510a013c2704d09812c2504909011c2304508810c210410801,
    shiftX 7 pairs111_0 0xf55dab956ead559ab155eab555aa954ea9551aa153ea754da9952ea5549a9151ea3545a8950ea1541a815,
    shiftX 7 pairs95_0 0xf65dcb996f2d659cb195f2b655ca994f29651ca193f2764dc9992f25649c9191f23645c8990f21641c819,
    shiftX 7 pairs79_0 0xf35d6b8d6dad3596b0d5dab3556a8d4da93516a0d3da734d698d2da5349690d1da3345688d0da1341680d,
    shiftX 7 pairs71_1 0x3e37b6f4de5bc3776ecdd5ba3736e4dc5b836f6dcdb5b636b6d4da5b43676ccd95b23636c4d85b035f6bcd75ae35b6b4d65ac3576acd55aa3536a4d45a834f69cd35a634b694d25a434768cd15a2343684d05a033f67ccf59e33b674ce59c33766ccd59a333664cc59832f65ccb59632b654ca59432764cc9592323644c859031f63cc758e31b634c658c31762cc558a313624c458830f61cc358630b614c258430760cc1582303604c05803,
    shiftX 7 pairs63_0 0xf45d8b916e2d4598b115e2b4558a914e294518a113e2744d89912e2544989111e2344588910e214418811,
    shiftX 7 pairs47_0 0x7caf15d2b856cad1592b055cab1552a854ca91512a053ca714d29852ca514929051ca314528850ca11412805,
    shiftX 7 pairs31_0 0xf25d4b896d2d2594b095d2b2554a894d292514a093d2724d49892d2524949091d2324548890d212414809,
    shiftX 7 pairs15_0 0xf75deb9d6fad759eb1d5fab755ea9d4fa9751ea1d3fa774de99d2fa5749e91d1fa3745e89d0fa1741e81d] : List (Strip sumRep 7))
private def rows11 := ([
    shiftX 11 pairs11_1 0x3e77bef5de7bc777eeddd7ba773ee5dc7b876fedddb7b676bed5da7b4767ecdd97b2763ec5d87b075febdd77ae75beb5d67ac757eadd57aa753ea5d47a874fe9dd37a674be95d27a4747e8dd17a2743e85d07a073fe7dcf79e73be75ce79c737e6dcd79a733e65cc79872fe5dcb79672be55ca794727e4dc9792723e45c879071fe3dc778e71be35c678c717e2dc578a713e25c478870fe1dc378670be15c2784707e0dc1782703e05c07807,
    shiftX 11 pairs3_0 0x7c2f05d0b816c2d0590b015c2b0550a814c290510a013c2704d09812c2504909011c2304508810c210410801,
    shiftX 11 pairs115_0 0xf55dab956ead559ab155eab555aa954ea9551aa153ea754da9952ea5549a9151ea3545a8950ea1541a815,
    shiftX 11 pairs99_0 0xf65dcb996f2d659cb195f2b655ca994f29651ca193f2764dc9992f25649c9191f23645c8990f21641c819,
    shiftX 11 pairs83_0 0xf35d6b8d6dad3596b0d5dab3556a8d4da93516a0d3da734d698d2da5349690d1da3345688d0da1341680d,
    shiftX 11 pairs75_1 0x3e37b6f4de5bc3776ecdd5ba3736e4dc5b836f6dcdb5b636b6d4da5b43676ccd95b23636c4d85b035f6bcd75ae35b6b4d65ac3576acd55aa3536a4d45a834f69cd35a634b694d25a434768cd15a2343684d05a033f67ccf59e33b674ce59c33766ccd59a333664cc59832f65ccb59632b654ca59432764cc9592323644c859031f63cc758e31b634c658c31762cc558a313624c458830f61cc358630b614c258430760cc1582303604c05803,
    shiftX 11 pairs67_0 0xf45d8b916e2d4598b115e2b4558a914e294518a113e2744d89912e2544989111e2344588910e214418811,
    shiftX 11 pairs51_0 0x7caf15d2b856cad1592b055cab1552a854ca91512a053ca714d29852ca514929051ca314528850ca11412805,
    shiftX 11 pairs35_0 0xf25d4b896d2d2594b095d2b2554a894d292514a093d2724d49892d2524949091d2324548890d212414809,
    shiftX 11 pairs19_0 0xf75deb9d6fad759eb1d5fab755ea9d4fa9751ea1d3fa774de99d2fa5749e91d1fa3745e89d0fa1741e81d] : List (Strip sumRep 11))
private def rows15 := ([
    shiftX 15 pairs15_1 0x3e77bef5de7bc777eeddd7ba773ee5dc7b876fedddb7b676bed5da7b4767ecdd97b2763ec5d87b075febdd77ae75beb5d67ac757eadd57aa753ea5d47a874fe9dd37a674be95d27a4747e8dd17a2743e85d07a073fe7dcf79e73be75ce79c737e6dcd79a733e65cc79872fe5dcb79672be55ca794727e4dc9792723e45c879071fe3dc778e71be35c678c717e2dc578a713e25c478870fe1dc378670be15c2784707e0dc1782703e05c07807,
    shiftX 15 pairs7_0 0x7c2f05d0b816c2d0590b015c2b0550a814c290510a013c2704d09812c2504909011c2304508810c210410801,
    shiftX 15 pairs119_0 0xf55dab956ead559ab155eab555aa954ea9551aa153ea754da9952ea5549a9151ea3545a8950ea1541a815,
    shiftX 15 pairs103_0 0xf65dcb996f2d659cb195f2b655ca994f29651ca193f2764dc9992f25649c9191f23645c8990f21641c819,
    shiftX 15 pairs87_0 0xf35d6b8d6dad3596b0d5dab3556a8d4da93516a0d3da734d698d2da5349690d1da3345688d0da1341680d,
    shiftX 15 pairs79_1 0x3e37b6f4de5bc3776ecdd5ba3736e4dc5b836f6dcdb5b636b6d4da5b43676ccd95b23636c4d85b035f6bcd75ae35b6b4d65ac3576acd55aa3536a4d45a834f69cd35a634b694d25a434768cd15a2343684d05a033f67ccf59e33b674ce59c33766ccd59a333664cc59832f65ccb59632b654ca59432764cc9592323644c859031f63cc758e31b634c658c31762cc558a313624c458830f61cc358630b614c258430760cc1582303604c05803,
    shiftX 15 pairs71_0 0xf45d8b916e2d4598b115e2b4558a914e294518a113e2744d89912e2544989111e2344588910e214418811,
    shiftX 15 pairs55_0 0x7caf15d2b856cad1592b055cab1552a854ca91512a053ca714d29852ca514929051ca314528850ca11412805,
    shiftX 15 pairs39_0 0xf25d4b896d2d2594b095d2b2554a894d292514a093d2724d49892d2524949091d2324548890d212414809,
    shiftX 15 pairs23_0 0xf75deb9d6fad759eb1d5fab755ea9d4fa9751ea1d3fa774de99d2fa5749e91d1fa3745e89d0fa1741e81d] : List (Strip sumRep 15))
private def rows19 := ([
    shiftX 19 pairs19_1 0x3e77bef5de7bc777eeddd7ba773ee5dc7b876fedddb7b676bed5da7b4767ecdd97b2763ec5d87b075febdd77ae75beb5d67ac757eadd57aa753ea5d47a874fe9dd37a674be95d27a4747e8dd17a2743e85d07a073fe7dcf79e73be75ce79c737e6dcd79a733e65cc79872fe5dcb79672be55ca794727e4dc9792723e45c879071fe3dc778e71be35c678c717e2dc578a713e25c478870fe1dc378670be15c2784707e0dc1782703e05c07807,
    shiftX 19 pairs11_0 0x7c2f05d0b816c2d0590b015c2b0550a814c290510a013c2704d09812c2504909011c2304508810c210410801,
    shiftX 19 pairs123_0 0xf55dab956ead559ab155eab555aa954ea9551aa153ea754da9952ea5549a9151ea3545a8950ea1541a815,
    shiftX 19 pairs107_0 0xf65dcb996f2d659cb195f2b655ca994f29651ca193f2764dc9992f25649c9191f23645c8990f21641c819,
    shiftX 19 pairs91_0 0xf35d6b8d6dad3596b0d5dab3556a8d4da93516a0d3da734d698d2da5349690d1da3345688d0da1341680d,
    shiftX 19 pairs83_1 0x3e37b6f4de5bc3776ecdd5ba3736e4dc5b836f6dcdb5b636b6d4da5b43676ccd95b23636c4d85b035f6bcd75ae35b6b4d65ac3576acd55aa3536a4d45a834f69cd35a634b694d25a434768cd15a2343684d05a033f67ccf59e33b674ce59c33766ccd59a333664cc59832f65ccb59632b654ca59432764cc9592323644c859031f63cc758e31b634c658c31762cc558a313624c458830f61cc358630b614c258430760cc1582303604c05803,
    shiftX 19 pairs75_0 0xf45d8b916e2d4598b115e2b4558a914e294518a113e2744d89912e2544989111e2344588910e214418811,
    shiftX 19 pairs59_0 0x7caf15d2b856cad1592b055cab1552a854ca91512a053ca714d29852ca514929051ca314528850ca11412805,
    shiftX 19 pairs43_0 0xf25d4b896d2d2594b095d2b2554a894d292514a093d2724d49892d2524949091d2324548890d212414809,
    shiftX 19 pairs27_0 0xf75deb9d6fad759eb1d5fab755ea9d4fa9751ea1d3fa774de99d2fa5749e91d1fa3745e89d0fa1741e81d] : List (Strip sumRep 19))
private def rows23 := ([
    shiftX 23 pairs23_1 0x3e77bef5de7bc777eeddd7ba773ee5dc7b876fedddb7b676bed5da7b4767ecdd97b2763ec5d87b075febdd77ae75beb5d67ac757eadd57aa753ea5d47a874fe9dd37a674be95d27a4747e8dd17a2743e85d07a073fe7dcf79e73be75ce79c737e6dcd79a733e65cc79872fe5dcb79672be55ca794727e4dc9792723e45c879071fe3dc778e71be35c678c717e2dc578a713e25c478870fe1dc378670be15c2784707e0dc1782703e05c07807,
    shiftX 23 pairs15_0 0x7c2f05d0b816c2d0590b015c2b0550a814c290510a013c2704d09812c2504909011c2304508810c210410801,
    shiftX 23 pairs127_0 0xf55dab956ead559ab155eab555aa954ea9551aa153ea754da9952ea5549a9151ea3545a8950ea1541a815,
    shiftX 23 pairs111_0 0xf65dcb996f2d659cb195f2b655ca994f29651ca193f2764dc9992f25649c9191f23645c8990f21641c819,
    shiftX 23 pairs95_0 0xf35d6b8d6dad3596b0d5dab3556a8d4da93516a0d3da734d698d2da5349690d1da3345688d0da1341680d,
    shiftX 23 pairs87_1 0x3e37b6f4de5bc3776ecdd5ba3736e4dc5b836f6dcdb5b636b6d4da5b43676ccd95b23636c4d85b035f6bcd75ae35b6b4d65ac3576acd55aa3536a4d45a834f69cd35a634b694d25a434768cd15a2343684d05a033f67ccf59e33b674ce59c33766ccd59a333664cc59832f65ccb59632b654ca59432764cc9592323644c859031f63cc758e31b634c658c31762cc558a313624c458830f61cc358630b614c258430760cc1582303604c05803,
    shiftX 23 pairs79_0 0xf45d8b916e2d4598b115e2b4558a914e294518a113e2744d89912e2544989111e2344588910e214418811,
    shiftX 23 pairs63_0 0x7caf15d2b856cad1592b055cab1552a854ca91512a053ca714d29852ca514929051ca314528850ca11412805,
    shiftX 23 pairs47_0 0xf25d4b896d2d2594b095d2b2554a894d292514a093d2724d49892d2524949091d2324548890d212414809,
    shiftX 23 pairs31_0 0xf75deb9d6fad759eb1d5fab755ea9d4fa9751ea1d3fa774de99d2fa5749e91d1fa3745e89d0fa1741e81d] : List (Strip sumRep 23))
private def rows27 := ([
    shiftX 27 pairs27_1 0x3e77bef5de7bc777eeddd7ba773ee5dc7b876fedddb7b676bed5da7b4767ecdd97b2763ec5d87b075febdd77ae75beb5d67ac757eadd57aa753ea5d47a874fe9dd37a674be95d27a4747e8dd17a2743e85d07a073fe7dcf79e73be75ce79c737e6dcd79a733e65cc79872fe5dcb79672be55ca794727e4dc9792723e45c879071fe3dc778e71be35c678c717e2dc578a713e25c478870fe1dc378670be15c2784707e0dc1782703e05c07807,
    shiftX 27 pairs19_0 0x7c2f05d0b816c2d0590b015c2b0550a814c290510a013c2704d09812c2504909011c2304508810c210410801,
    shiftX 27 pairs3_0 0xf55dab956ead559ab155eab555aa954ea9551aa153ea754da9952ea5549a9151ea3545a8950ea1541a815,
    shiftX 27 pairs115_0 0xf65dcb996f2d659cb195f2b655ca994f29651ca193f2764dc9992f25649c9191f23645c8990f21641c819,
    shiftX 27 pairs99_0 0xf35d6b8d6dad3596b0d5dab3556a8d4da93516a0d3da734d698d2da5349690d1da3345688d0da1341680d,
    shiftX 27 pairs91_1 0x3e37b6f4de5bc3776ecdd5ba3736e4dc5b836f6dcdb5b636b6d4da5b43676ccd95b23636c4d85b035f6bcd75ae35b6b4d65ac3576acd55aa3536a4d45a834f69cd35a634b694d25a434768cd15a2343684d05a033f67ccf59e33b674ce59c33766ccd59a333664cc59832f65ccb59632b654ca59432764cc9592323644c859031f63cc758e31b634c658c31762cc558a313624c458830f61cc358630b614c258430760cc1582303604c05803,
    shiftX 27 pairs83_0 0xf45d8b916e2d4598b115e2b4558a914e294518a113e2744d89912e2544989111e2344588910e214418811,
    shiftX 27 pairs67_0 0x7caf15d2b856cad1592b055cab1552a854ca91512a053ca714d29852ca514929051ca314528850ca11412805,
    shiftX 27 pairs51_0 0xf25d4b896d2d2594b095d2b2554a894d292514a093d2724d49892d2524949091d2324548890d212414809,
    shiftX 27 pairs35_0 0xf75deb9d6fad759eb1d5fab755ea9d4fa9751ea1d3fa774de99d2fa5749e91d1fa3745e89d0fa1741e81d] : List (Strip sumRep 27))
private def rows31 := ([
    shiftX 31 pairs31_1 0x3e77bef5de7bc777eeddd7ba773ee5dc7b876fedddb7b676bed5da7b4767ecdd97b2763ec5d87b075febdd77ae75beb5d67ac757eadd57aa753ea5d47a874fe9dd37a674be95d27a4747e8dd17a2743e85d07a073fe7dcf79e73be75ce79c737e6dcd79a733e65cc79872fe5dcb79672be55ca794727e4dc9792723e45c879071fe3dc778e71be35c678c717e2dc578a713e25c478870fe1dc378670be15c2784707e0dc1782703e05c07807,
    shiftX 31 pairs23_0 0x7c2f05d0b816c2d0590b015c2b0550a814c290510a013c2704d09812c2504909011c2304508810c210410801,
    shiftX 31 pairs7_0 0xf55dab956ead559ab155eab555aa954ea9551aa153ea754da9952ea5549a9151ea3545a8950ea1541a815,
    shiftX 31 pairs119_0 0xf65dcb996f2d659cb195f2b655ca994f29651ca193f2764dc9992f25649c9191f23645c8990f21641c819,
    shiftX 31 pairs103_0 0xf35d6b8d6dad3596b0d5dab3556a8d4da93516a0d3da734d698d2da5349690d1da3345688d0da1341680d,
    shiftX 31 pairs95_1 0x3e37b6f4de5bc3776ecdd5ba3736e4dc5b836f6dcdb5b636b6d4da5b43676ccd95b23636c4d85b035f6bcd75ae35b6b4d65ac3576acd55aa3536a4d45a834f69cd35a634b694d25a434768cd15a2343684d05a033f67ccf59e33b674ce59c33766ccd59a333664cc59832f65ccb59632b654ca59432764cc9592323644c859031f63cc758e31b634c658c31762cc558a313624c458830f61cc358630b614c258430760cc1582303604c05803,
    shiftX 31 pairs87_0 0xf45d8b916e2d4598b115e2b4558a914e294518a113e2744d89912e2544989111e2344588910e214418811,
    shiftX 31 pairs71_0 0x7caf15d2b856cad1592b055cab1552a854ca91512a053ca714d29852ca514929051ca314528850ca11412805,
    shiftX 31 pairs55_0 0xf25d4b896d2d2594b095d2b2554a894d292514a093d2724d49892d2524949091d2324548890d212414809,
    shiftX 31 pairs39_0 0xf75deb9d6fad759eb1d5fab755ea9d4fa9751ea1d3fa774de99d2fa5749e91d1fa3745e89d0fa1741e81d] : List (Strip sumRep 31))
private def rows35 := ([
    shiftX 35 pairs35_1 0x3e77bef5de7bc777eeddd7ba773ee5dc7b876fedddb7b676bed5da7b4767ecdd97b2763ec5d87b075febdd77ae75beb5d67ac757eadd57aa753ea5d47a874fe9dd37a674be95d27a4747e8dd17a2743e85d07a073fe7dcf79e73be75ce79c737e6dcd79a733e65cc79872fe5dcb79672be55ca794727e4dc9792723e45c879071fe3dc778e71be35c678c717e2dc578a713e25c478870fe1dc378670be15c2784707e0dc1782703e05c07807,
    shiftX 35 pairs27_0 0x7c2f05d0b816c2d0590b015c2b0550a814c290510a013c2704d09812c2504909011c2304508810c210410801,
    shiftX 35 pairs11_0 0xf55dab956ead559ab155eab555aa954ea9551aa153ea754da9952ea5549a9151ea3545a8950ea1541a815,
    shiftX 35 pairs123_0 0xf65dcb996f2d659cb195f2b655ca994f29651ca193f2764dc9992f25649c9191f23645c8990f21641c819,
    shiftX 35 pairs107_0 0xf35d6b8d6dad3596b0d5dab3556a8d4da93516a0d3da734d698d2da5349690d1da3345688d0da1341680d,
    shiftX 35 pairs99_1 0x3e37b6f4de5bc3776ecdd5ba3736e4dc5b836f6dcdb5b636b6d4da5b43676ccd95b23636c4d85b035f6bcd75ae35b6b4d65ac3576acd55aa3536a4d45a834f69cd35a634b694d25a434768cd15a2343684d05a033f67ccf59e33b674ce59c33766ccd59a333664cc59832f65ccb59632b654ca59432764cc9592323644c859031f63cc758e31b634c658c31762cc558a313624c458830f61cc358630b614c258430760cc1582303604c05803,
    shiftX 35 pairs91_0 0xf45d8b916e2d4598b115e2b4558a914e294518a113e2744d89912e2544989111e2344588910e214418811,
    shiftX 35 pairs75_0 0x7caf15d2b856cad1592b055cab1552a854ca91512a053ca714d29852ca514929051ca314528850ca11412805,
    shiftX 35 pairs59_0 0xf25d4b896d2d2594b095d2b2554a894d292514a093d2724d49892d2524949091d2324548890d212414809,
    shiftX 35 pairs43_0 0xf75deb9d6fad759eb1d5fab755ea9d4fa9751ea1d3fa774de99d2fa5749e91d1fa3745e89d0fa1741e81d] : List (Strip sumRep 35))
private def rows39 := ([
    shiftX 39 pairs39_1 0x3e77bef5de7bc777eeddd7ba773ee5dc7b876fedddb7b676bed5da7b4767ecdd97b2763ec5d87b075febdd77ae75beb5d67ac757eadd57aa753ea5d47a874fe9dd37a674be95d27a4747e8dd17a2743e85d07a073fe7dcf79e73be75ce79c737e6dcd79a733e65cc79872fe5dcb79672be55ca794727e4dc9792723e45c879071fe3dc778e71be35c678c717e2dc578a713e25c478870fe1dc378670be15c2784707e0dc1782703e05c07807,
    shiftX 39 pairs31_0 0x7c2f05d0b816c2d0590b015c2b0550a814c290510a013c2704d09812c2504909011c2304508810c210410801,
    shiftX 39 pairs15_0 0xf55dab956ead559ab155eab555aa954ea9551aa153ea754da9952ea5549a9151ea3545a8950ea1541a815,
    shiftX 39 pairs127_0 0xf65dcb996f2d659cb195f2b655ca994f29651ca193f2764dc9992f25649c9191f23645c8990f21641c819,
    shiftX 39 pairs111_0 0xf35d6b8d6dad3596b0d5dab3556a8d4da93516a0d3da734d698d2da5349690d1da3345688d0da1341680d,
    shiftX 39 pairs103_1 0x3e37b6f4de5bc3776ecdd5ba3736e4dc5b836f6dcdb5b636b6d4da5b43676ccd95b23636c4d85b035f6bcd75ae35b6b4d65ac3576acd55aa3536a4d45a834f69cd35a634b694d25a434768cd15a2343684d05a033f67ccf59e33b674ce59c33766ccd59a333664cc59832f65ccb59632b654ca59432764cc9592323644c859031f63cc758e31b634c658c31762cc558a313624c458830f61cc358630b614c258430760cc1582303604c05803,
    shiftX 39 pairs95_0 0xf45d8b916e2d4598b115e2b4558a914e294518a113e2744d89912e2544989111e2344588910e214418811,
    shiftX 39 pairs79_0 0x7caf15d2b856cad1592b055cab1552a854ca91512a053ca714d29852ca514929051ca314528850ca11412805,
    shiftX 39 pairs63_0 0xf25d4b896d2d2594b095d2b2554a894d292514a093d2724d49892d2524949091d2324548890d212414809,
    shiftX 39 pairs47_0 0xf75deb9d6fad759eb1d5fab755ea9d4fa9751ea1d3fa774de99d2fa5749e91d1fa3745e89d0fa1741e81d] : List (Strip sumRep 39))
private def rows43 := ([
    shiftX 43 pairs43_1 0x3e77bef5de7bc777eeddd7ba773ee5dc7b876fedddb7b676bed5da7b4767ecdd97b2763ec5d87b075febdd77ae75beb5d67ac757eadd57aa753ea5d47a874fe9dd37a674be95d27a4747e8dd17a2743e85d07a073fe7dcf79e73be75ce79c737e6dcd79a733e65cc79872fe5dcb79672be55ca794727e4dc9792723e45c879071fe3dc778e71be35c678c717e2dc578a713e25c478870fe1dc378670be15c2784707e0dc1782703e05c07807,
    shiftX 43 pairs35_0 0x7c2f05d0b816c2d0590b015c2b0550a814c290510a013c2704d09812c2504909011c2304508810c210410801,
    shiftX 43 pairs19_0 0xf55dab956ead559ab155eab555aa954ea9551aa153ea754da9952ea5549a9151ea3545a8950ea1541a815,
    shiftX 43 pairs3_0 0xf65dcb996f2d659cb195f2b655ca994f29651ca193f2764dc9992f25649c9191f23645c8990f21641c819,
    shiftX 43 pairs115_0 0xf35d6b8d6dad3596b0d5dab3556a8d4da93516a0d3da734d698d2da5349690d1da3345688d0da1341680d,
    shiftX 43 pairs107_1 0x3e37b6f4de5bc3776ecdd5ba3736e4dc5b836f6dcdb5b636b6d4da5b43676ccd95b23636c4d85b035f6bcd75ae35b6b4d65ac3576acd55aa3536a4d45a834f69cd35a634b694d25a434768cd15a2343684d05a033f67ccf59e33b674ce59c33766ccd59a333664cc59832f65ccb59632b654ca59432764cc9592323644c859031f63cc758e31b634c658c31762cc558a313624c458830f61cc358630b614c258430760cc1582303604c05803,
    shiftX 43 pairs99_0 0xf45d8b916e2d4598b115e2b4558a914e294518a113e2744d89912e2544989111e2344588910e214418811,
    shiftX 43 pairs83_0 0x7caf15d2b856cad1592b055cab1552a854ca91512a053ca714d29852ca514929051ca314528850ca11412805,
    shiftX 43 pairs67_0 0xf25d4b896d2d2594b095d2b2554a894d292514a093d2724d49892d2524949091d2324548890d212414809,
    shiftX 43 pairs51_0 0xf75deb9d6fad759eb1d5fab755ea9d4fa9751ea1d3fa774de99d2fa5749e91d1fa3745e89d0fa1741e81d] : List (Strip sumRep 43))
private def rows47 := ([
    shiftX 47 pairs47_1 0x3e77bef5de7bc777eeddd7ba773ee5dc7b876fedddb7b676bed5da7b4767ecdd97b2763ec5d87b075febdd77ae75beb5d67ac757eadd57aa753ea5d47a874fe9dd37a674be95d27a4747e8dd17a2743e85d07a073fe7dcf79e73be75ce79c737e6dcd79a733e65cc79872fe5dcb79672be55ca794727e4dc9792723e45c879071fe3dc778e71be35c678c717e2dc578a713e25c478870fe1dc378670be15c2784707e0dc1782703e05c07807,
    shiftX 47 pairs39_0 0x7c2f05d0b816c2d0590b015c2b0550a814c290510a013c2704d09812c2504909011c2304508810c210410801,
    shiftX 47 pairs23_0 0xf55dab956ead559ab155eab555aa954ea9551aa153ea754da9952ea5549a9151ea3545a8950ea1541a815,
    shiftX 47 pairs7_0 0xf65dcb996f2d659cb195f2b655ca994f29651ca193f2764dc9992f25649c9191f23645c8990f21641c819,
    shiftX 47 pairs119_0 0xf35d6b8d6dad3596b0d5dab3556a8d4da93516a0d3da734d698d2da5349690d1da3345688d0da1341680d,
    shiftX 47 pairs111_1 0x3e37b6f4de5bc3776ecdd5ba3736e4dc5b836f6dcdb5b636b6d4da5b43676ccd95b23636c4d85b035f6bcd75ae35b6b4d65ac3576acd55aa3536a4d45a834f69cd35a634b694d25a434768cd15a2343684d05a033f67ccf59e33b674ce59c33766ccd59a333664cc59832f65ccb59632b654ca59432764cc9592323644c859031f63cc758e31b634c658c31762cc558a313624c458830f61cc358630b614c258430760cc1582303604c05803,
    shiftX 47 pairs103_0 0xf45d8b916e2d4598b115e2b4558a914e294518a113e2744d89912e2544989111e2344588910e214418811,
    shiftX 47 pairs87_0 0x7caf15d2b856cad1592b055cab1552a854ca91512a053ca714d29852ca514929051ca314528850ca11412805,
    shiftX 47 pairs71_0 0xf25d4b896d2d2594b095d2b2554a894d292514a093d2724d49892d2524949091d2324548890d212414809,
    shiftX 47 pairs55_0 0xf75deb9d6fad759eb1d5fab755ea9d4fa9751ea1d3fa774de99d2fa5749e91d1fa3745e89d0fa1741e81d] : List (Strip sumRep 47))
private def rows51 := ([
    shiftX 51 pairs51_1 0x3e77bef5de7bc777eeddd7ba773ee5dc7b876fedddb7b676bed5da7b4767ecdd97b2763ec5d87b075febdd77ae75beb5d67ac757eadd57aa753ea5d47a874fe9dd37a674be95d27a4747e8dd17a2743e85d07a073fe7dcf79e73be75ce79c737e6dcd79a733e65cc79872fe5dcb79672be55ca794727e4dc9792723e45c879071fe3dc778e71be35c678c717e2dc578a713e25c478870fe1dc378670be15c2784707e0dc1782703e05c07807,
    shiftX 51 pairs43_0 0x7c2f05d0b816c2d0590b015c2b0550a814c290510a013c2704d09812c2504909011c2304508810c210410801,
    shiftX 51 pairs27_0 0xf55dab956ead559ab155eab555aa954ea9551aa153ea754da9952ea5549a9151ea3545a8950ea1541a815,
    shiftX 51 pairs11_0 0xf65dcb996f2d659cb195f2b655ca994f29651ca193f2764dc9992f25649c9191f23645c8990f21641c819,
    shiftX 51 pairs123_0 0xf35d6b8d6dad3596b0d5dab3556a8d4da93516a0d3da734d698d2da5349690d1da3345688d0da1341680d,
    shiftX 51 pairs115_1 0x3e37b6f4de5bc3776ecdd5ba3736e4dc5b836f6dcdb5b636b6d4da5b43676ccd95b23636c4d85b035f6bcd75ae35b6b4d65ac3576acd55aa3536a4d45a834f69cd35a634b694d25a434768cd15a2343684d05a033f67ccf59e33b674ce59c33766ccd59a333664cc59832f65ccb59632b654ca59432764cc9592323644c859031f63cc758e31b634c658c31762cc558a313624c458830f61cc358630b614c258430760cc1582303604c05803,
    shiftX 51 pairs107_0 0xf45d8b916e2d4598b115e2b4558a914e294518a113e2744d89912e2544989111e2344588910e214418811,
    shiftX 51 pairs91_0 0x7caf15d2b856cad1592b055cab1552a854ca91512a053ca714d29852ca514929051ca314528850ca11412805,
    shiftX 51 pairs75_0 0xf25d4b896d2d2594b095d2b2554a894d292514a093d2724d49892d2524949091d2324548890d212414809,
    shiftX 51 pairs59_0 0xf75deb9d6fad759eb1d5fab755ea9d4fa9751ea1d3fa774de99d2fa5749e91d1fa3745e89d0fa1741e81d] : List (Strip sumRep 51))
private def rows55 := ([
    shiftX 55 pairs55_1 0x3e77bef5de7bc777eeddd7ba773ee5dc7b876fedddb7b676bed5da7b4767ecdd97b2763ec5d87b075febdd77ae75beb5d67ac757eadd57aa753ea5d47a874fe9dd37a674be95d27a4747e8dd17a2743e85d07a073fe7dcf79e73be75ce79c737e6dcd79a733e65cc79872fe5dcb79672be55ca794727e4dc9792723e45c879071fe3dc778e71be35c678c717e2dc578a713e25c478870fe1dc378670be15c2784707e0dc1782703e05c07807,
    shiftX 55 pairs47_0 0x7c2f05d0b816c2d0590b015c2b0550a814c290510a013c2704d09812c2504909011c2304508810c210410801,
    shiftX 55 pairs31_0 0xf55dab956ead559ab155eab555aa954ea9551aa153ea754da9952ea5549a9151ea3545a8950ea1541a815,
    shiftX 55 pairs15_0 0xf65dcb996f2d659cb195f2b655ca994f29651ca193f2764dc9992f25649c9191f23645c8990f21641c819,
    shiftX 55 pairs127_0 0xf35d6b8d6dad3596b0d5dab3556a8d4da93516a0d3da734d698d2da5349690d1da3345688d0da1341680d,
    shiftX 55 pairs119_1 0x3e37b6f4de5bc3776ecdd5ba3736e4dc5b836f6dcdb5b636b6d4da5b43676ccd95b23636c4d85b035f6bcd75ae35b6b4d65ac3576acd55aa3536a4d45a834f69cd35a634b694d25a434768cd15a2343684d05a033f67ccf59e33b674ce59c33766ccd59a333664cc59832f65ccb59632b654ca59432764cc9592323644c859031f63cc758e31b634c658c31762cc558a313624c458830f61cc358630b614c258430760cc1582303604c05803,
    shiftX 55 pairs111_0 0xf45d8b916e2d4598b115e2b4558a914e294518a113e2744d89912e2544989111e2344588910e214418811,
    shiftX 55 pairs95_0 0x7caf15d2b856cad1592b055cab1552a854ca91512a053ca714d29852ca514929051ca314528850ca11412805,
    shiftX 55 pairs79_0 0xf25d4b896d2d2594b095d2b2554a894d292514a093d2724d49892d2524949091d2324548890d212414809,
    shiftX 55 pairs63_0 0xf75deb9d6fad759eb1d5fab755ea9d4fa9751ea1d3fa774de99d2fa5749e91d1fa3745e89d0fa1741e81d] : List (Strip sumRep 55))
private def rows59 := ([
    shiftX 59 pairs59_1 0x3e77bef5de7bc777eeddd7ba773ee5dc7b876fedddb7b676bed5da7b4767ecdd97b2763ec5d87b075febdd77ae75beb5d67ac757eadd57aa753ea5d47a874fe9dd37a674be95d27a4747e8dd17a2743e85d07a073fe7dcf79e73be75ce79c737e6dcd79a733e65cc79872fe5dcb79672be55ca794727e4dc9792723e45c879071fe3dc778e71be35c678c717e2dc578a713e25c478870fe1dc378670be15c2784707e0dc1782703e05c07807,
    shiftX 59 pairs51_0 0x7c2f05d0b816c2d0590b015c2b0550a814c290510a013c2704d09812c2504909011c2304508810c210410801,
    shiftX 59 pairs35_0 0xf55dab956ead559ab155eab555aa954ea9551aa153ea754da9952ea5549a9151ea3545a8950ea1541a815,
    shiftX 59 pairs19_0 0xf65dcb996f2d659cb195f2b655ca994f29651ca193f2764dc9992f25649c9191f23645c8990f21641c819,
    shiftX 59 pairs3_0 0xf35d6b8d6dad3596b0d5dab3556a8d4da93516a0d3da734d698d2da5349690d1da3345688d0da1341680d,
    shiftX 59 pairs123_1 0x3e37b6f4de5bc3776ecdd5ba3736e4dc5b836f6dcdb5b636b6d4da5b43676ccd95b23636c4d85b035f6bcd75ae35b6b4d65ac3576acd55aa3536a4d45a834f69cd35a634b694d25a434768cd15a2343684d05a033f67ccf59e33b674ce59c33766ccd59a333664cc59832f65ccb59632b654ca59432764cc9592323644c859031f63cc758e31b634c658c31762cc558a313624c458830f61cc358630b614c258430760cc1582303604c05803,
    shiftX 59 pairs115_0 0xf45d8b916e2d4598b115e2b4558a914e294518a113e2744d89912e2544989111e2344588910e214418811,
    shiftX 59 pairs99_0 0x7caf15d2b856cad1592b055cab1552a854ca91512a053ca714d29852ca514929051ca314528850ca11412805,
    shiftX 59 pairs83_0 0xf25d4b896d2d2594b095d2b2554a894d292514a093d2724d49892d2524949091d2324548890d212414809,
    shiftX 59 pairs67_0 0xf75deb9d6fad759eb1d5fab755ea9d4fa9751ea1d3fa774de99d2fa5749e91d1fa3745e89d0fa1741e81d] : List (Strip sumRep 59))
private def rows63 := ([
    shiftX 63 pairs63_1 0x3e77bef5de7bc777eeddd7ba773ee5dc7b876fedddb7b676bed5da7b4767ecdd97b2763ec5d87b075febdd77ae75beb5d67ac757eadd57aa753ea5d47a874fe9dd37a674be95d27a4747e8dd17a2743e85d07a073fe7dcf79e73be75ce79c737e6dcd79a733e65cc79872fe5dcb79672be55ca794727e4dc9792723e45c879071fe3dc778e71be35c678c717e2dc578a713e25c478870fe1dc378670be15c2784707e0dc1782703e05c07807,
    shiftX 63 pairs55_0 0x7c2f05d0b816c2d0590b015c2b0550a814c290510a013c2704d09812c2504909011c2304508810c210410801,
    shiftX 63 pairs39_0 0xf55dab956ead559ab155eab555aa954ea9551aa153ea754da9952ea5549a9151ea3545a8950ea1541a815,
    shiftX 63 pairs23_0 0xf65dcb996f2d659cb195f2b655ca994f29651ca193f2764dc9992f25649c9191f23645c8990f21641c819,
    shiftX 63 pairs7_0 0xf35d6b8d6dad3596b0d5dab3556a8d4da93516a0d3da734d698d2da5349690d1da3345688d0da1341680d,
    shiftX 63 pairs127_1 0x3e37b6f4de5bc3776ecdd5ba3736e4dc5b836f6dcdb5b636b6d4da5b43676ccd95b23636c4d85b035f6bcd75ae35b6b4d65ac3576acd55aa3536a4d45a834f69cd35a634b694d25a434768cd15a2343684d05a033f67ccf59e33b674ce59c33766ccd59a333664cc59832f65ccb59632b654ca59432764cc9592323644c859031f63cc758e31b634c658c31762cc558a313624c458830f61cc358630b614c258430760cc1582303604c05803,
    shiftX 63 pairs119_0 0xf45d8b916e2d4598b115e2b4558a914e294518a113e2744d89912e2544989111e2344588910e214418811,
    shiftX 63 pairs103_0 0x7caf15d2b856cad1592b055cab1552a854ca91512a053ca714d29852ca514929051ca314528850ca11412805,
    shiftX 63 pairs87_0 0xf25d4b896d2d2594b095d2b2554a894d292514a093d2724d49892d2524949091d2324548890d212414809,
    shiftX 63 pairs71_0 0xf75deb9d6fad759eb1d5fab755ea9d4fa9751ea1d3fa774de99d2fa5749e91d1fa3745e89d0fa1741e81d] : List (Strip sumRep 63))
private def rows67 := ([
    shiftX 67 pairs67_1 0x3e77bef5de7bc777eeddd7ba773ee5dc7b876fedddb7b676bed5da7b4767ecdd97b2763ec5d87b075febdd77ae75beb5d67ac757eadd57aa753ea5d47a874fe9dd37a674be95d27a4747e8dd17a2743e85d07a073fe7dcf79e73be75ce79c737e6dcd79a733e65cc79872fe5dcb79672be55ca794727e4dc9792723e45c879071fe3dc778e71be35c678c717e2dc578a713e25c478870fe1dc378670be15c2784707e0dc1782703e05c07807,
    shiftX 67 pairs59_0 0x7c2f05d0b816c2d0590b015c2b0550a814c290510a013c2704d09812c2504909011c2304508810c210410801,
    shiftX 67 pairs43_0 0xf55dab956ead559ab155eab555aa954ea9551aa153ea754da9952ea5549a9151ea3545a8950ea1541a815,
    shiftX 67 pairs27_0 0xf65dcb996f2d659cb195f2b655ca994f29651ca193f2764dc9992f25649c9191f23645c8990f21641c819,
    shiftX 67 pairs11_0 0xf35d6b8d6dad3596b0d5dab3556a8d4da93516a0d3da734d698d2da5349690d1da3345688d0da1341680d,
    shiftX 67 pairs3_1 0x3e37b6f4de5bc3776ecdd5ba3736e4dc5b836f6dcdb5b636b6d4da5b43676ccd95b23636c4d85b035f6bcd75ae35b6b4d65ac3576acd55aa3536a4d45a834f69cd35a634b694d25a434768cd15a2343684d05a033f67ccf59e33b674ce59c33766ccd59a333664cc59832f65ccb59632b654ca59432764cc9592323644c859031f63cc758e31b634c658c31762cc558a313624c458830f61cc358630b614c258430760cc1582303604c05803,
    shiftX 67 pairs123_0 0xf45d8b916e2d4598b115e2b4558a914e294518a113e2744d89912e2544989111e2344588910e214418811,
    shiftX 67 pairs107_0 0x7caf15d2b856cad1592b055cab1552a854ca91512a053ca714d29852ca514929051ca314528850ca11412805,
    shiftX 67 pairs91_0 0xf25d4b896d2d2594b095d2b2554a894d292514a093d2724d49892d2524949091d2324548890d212414809,
    shiftX 67 pairs75_0 0xf75deb9d6fad759eb1d5fab755ea9d4fa9751ea1d3fa774de99d2fa5749e91d1fa3745e89d0fa1741e81d] : List (Strip sumRep 67))
private def rows71 := ([
    shiftX 71 pairs71_1 0x3e77bef5de7bc777eeddd7ba773ee5dc7b876fedddb7b676bed5da7b4767ecdd97b2763ec5d87b075febdd77ae75beb5d67ac757eadd57aa753ea5d47a874fe9dd37a674be95d27a4747e8dd17a2743e85d07a073fe7dcf79e73be75ce79c737e6dcd79a733e65cc79872fe5dcb79672be55ca794727e4dc9792723e45c879071fe3dc778e71be35c678c717e2dc578a713e25c478870fe1dc378670be15c2784707e0dc1782703e05c07807,
    shiftX 71 pairs63_0 0x7c2f05d0b816c2d0590b015c2b0550a814c290510a013c2704d09812c2504909011c2304508810c210410801,
    shiftX 71 pairs47_0 0xf55dab956ead559ab155eab555aa954ea9551aa153ea754da9952ea5549a9151ea3545a8950ea1541a815,
    shiftX 71 pairs31_0 0xf65dcb996f2d659cb195f2b655ca994f29651ca193f2764dc9992f25649c9191f23645c8990f21641c819,
    shiftX 71 pairs15_0 0xf35d6b8d6dad3596b0d5dab3556a8d4da93516a0d3da734d698d2da5349690d1da3345688d0da1341680d,
    shiftX 71 pairs7_1 0x3e37b6f4de5bc3776ecdd5ba3736e4dc5b836f6dcdb5b636b6d4da5b43676ccd95b23636c4d85b035f6bcd75ae35b6b4d65ac3576acd55aa3536a4d45a834f69cd35a634b694d25a434768cd15a2343684d05a033f67ccf59e33b674ce59c33766ccd59a333664cc59832f65ccb59632b654ca59432764cc9592323644c859031f63cc758e31b634c658c31762cc558a313624c458830f61cc358630b614c258430760cc1582303604c05803,
    shiftX 71 pairs127_0 0xf45d8b916e2d4598b115e2b4558a914e294518a113e2744d89912e2544989111e2344588910e214418811,
    shiftX 71 pairs111_0 0x7caf15d2b856cad1592b055cab1552a854ca91512a053ca714d29852ca514929051ca314528850ca11412805,
    shiftX 71 pairs95_0 0xf25d4b896d2d2594b095d2b2554a894d292514a093d2724d49892d2524949091d2324548890d212414809,
    shiftX 71 pairs79_0 0xf75deb9d6fad759eb1d5fab755ea9d4fa9751ea1d3fa774de99d2fa5749e91d1fa3745e89d0fa1741e81d] : List (Strip sumRep 71))
private def rows75 := ([
    shiftX 75 pairs75_1 0x3e77bef5de7bc777eeddd7ba773ee5dc7b876fedddb7b676bed5da7b4767ecdd97b2763ec5d87b075febdd77ae75beb5d67ac757eadd57aa753ea5d47a874fe9dd37a674be95d27a4747e8dd17a2743e85d07a073fe7dcf79e73be75ce79c737e6dcd79a733e65cc79872fe5dcb79672be55ca794727e4dc9792723e45c879071fe3dc778e71be35c678c717e2dc578a713e25c478870fe1dc378670be15c2784707e0dc1782703e05c07807,
    shiftX 75 pairs67_0 0x7c2f05d0b816c2d0590b015c2b0550a814c290510a013c2704d09812c2504909011c2304508810c210410801,
    shiftX 75 pairs51_0 0xf55dab956ead559ab155eab555aa954ea9551aa153ea754da9952ea5549a9151ea3545a8950ea1541a815,
    shiftX 75 pairs35_0 0xf65dcb996f2d659cb195f2b655ca994f29651ca193f2764dc9992f25649c9191f23645c8990f21641c819,
    shiftX 75 pairs19_0 0xf35d6b8d6dad3596b0d5dab3556a8d4da93516a0d3da734d698d2da5349690d1da3345688d0da1341680d,
    shiftX 75 pairs11_1 0x3e37b6f4de5bc3776ecdd5ba3736e4dc5b836f6dcdb5b636b6d4da5b43676ccd95b23636c4d85b035f6bcd75ae35b6b4d65ac3576acd55aa3536a4d45a834f69cd35a634b694d25a434768cd15a2343684d05a033f67ccf59e33b674ce59c33766ccd59a333664cc59832f65ccb59632b654ca59432764cc9592323644c859031f63cc758e31b634c658c31762cc558a313624c458830f61cc358630b614c258430760cc1582303604c05803,
    shiftX 75 pairs3_0 0xf45d8b916e2d4598b115e2b4558a914e294518a113e2744d89912e2544989111e2344588910e214418811,
    shiftX 75 pairs115_0 0x7caf15d2b856cad1592b055cab1552a854ca91512a053ca714d29852ca514929051ca314528850ca11412805,
    shiftX 75 pairs99_0 0xf25d4b896d2d2594b095d2b2554a894d292514a093d2724d49892d2524949091d2324548890d212414809,
    shiftX 75 pairs83_0 0xf75deb9d6fad759eb1d5fab755ea9d4fa9751ea1d3fa774de99d2fa5749e91d1fa3745e89d0fa1741e81d] : List (Strip sumRep 75))
private def rows79 := ([
    shiftX 79 pairs79_1 0x3e77bef5de7bc777eeddd7ba773ee5dc7b876fedddb7b676bed5da7b4767ecdd97b2763ec5d87b075febdd77ae75beb5d67ac757eadd57aa753ea5d47a874fe9dd37a674be95d27a4747e8dd17a2743e85d07a073fe7dcf79e73be75ce79c737e6dcd79a733e65cc79872fe5dcb79672be55ca794727e4dc9792723e45c879071fe3dc778e71be35c678c717e2dc578a713e25c478870fe1dc378670be15c2784707e0dc1782703e05c07807,
    shiftX 79 pairs71_0 0x7c2f05d0b816c2d0590b015c2b0550a814c290510a013c2704d09812c2504909011c2304508810c210410801,
    shiftX 79 pairs55_0 0xf55dab956ead559ab155eab555aa954ea9551aa153ea754da9952ea5549a9151ea3545a8950ea1541a815,
    shiftX 79 pairs39_0 0xf65dcb996f2d659cb195f2b655ca994f29651ca193f2764dc9992f25649c9191f23645c8990f21641c819,
    shiftX 79 pairs23_0 0xf35d6b8d6dad3596b0d5dab3556a8d4da93516a0d3da734d698d2da5349690d1da3345688d0da1341680d,
    shiftX 79 pairs15_1 0x3e37b6f4de5bc3776ecdd5ba3736e4dc5b836f6dcdb5b636b6d4da5b43676ccd95b23636c4d85b035f6bcd75ae35b6b4d65ac3576acd55aa3536a4d45a834f69cd35a634b694d25a434768cd15a2343684d05a033f67ccf59e33b674ce59c33766ccd59a333664cc59832f65ccb59632b654ca59432764cc9592323644c859031f63cc758e31b634c658c31762cc558a313624c458830f61cc358630b614c258430760cc1582303604c05803,
    shiftX 79 pairs7_0 0xf45d8b916e2d4598b115e2b4558a914e294518a113e2744d89912e2544989111e2344588910e214418811,
    shiftX 79 pairs119_0 0x7caf15d2b856cad1592b055cab1552a854ca91512a053ca714d29852ca514929051ca314528850ca11412805,
    shiftX 79 pairs103_0 0xf25d4b896d2d2594b095d2b2554a894d292514a093d2724d49892d2524949091d2324548890d212414809,
    shiftX 79 pairs87_0 0xf75deb9d6fad759eb1d5fab755ea9d4fa9751ea1d3fa774de99d2fa5749e91d1fa3745e89d0fa1741e81d] : List (Strip sumRep 79))
private def rows83 := ([
    shiftX 83 pairs83_1 0x3e77bef5de7bc777eeddd7ba773ee5dc7b876fedddb7b676bed5da7b4767ecdd97b2763ec5d87b075febdd77ae75beb5d67ac757eadd57aa753ea5d47a874fe9dd37a674be95d27a4747e8dd17a2743e85d07a073fe7dcf79e73be75ce79c737e6dcd79a733e65cc79872fe5dcb79672be55ca794727e4dc9792723e45c879071fe3dc778e71be35c678c717e2dc578a713e25c478870fe1dc378670be15c2784707e0dc1782703e05c07807,
    shiftX 83 pairs75_0 0x7c2f05d0b816c2d0590b015c2b0550a814c290510a013c2704d09812c2504909011c2304508810c210410801,
    shiftX 83 pairs59_0 0xf55dab956ead559ab155eab555aa954ea9551aa153ea754da9952ea5549a9151ea3545a8950ea1541a815,
    shiftX 83 pairs43_0 0xf65dcb996f2d659cb195f2b655ca994f29651ca193f2764dc9992f25649c9191f23645c8990f21641c819,
    shiftX 83 pairs27_0 0xf35d6b8d6dad3596b0d5dab3556a8d4da93516a0d3da734d698d2da5349690d1da3345688d0da1341680d,
    shiftX 83 pairs19_1 0x3e37b6f4de5bc3776ecdd5ba3736e4dc5b836f6dcdb5b636b6d4da5b43676ccd95b23636c4d85b035f6bcd75ae35b6b4d65ac3576acd55aa3536a4d45a834f69cd35a634b694d25a434768cd15a2343684d05a033f67ccf59e33b674ce59c33766ccd59a333664cc59832f65ccb59632b654ca59432764cc9592323644c859031f63cc758e31b634c658c31762cc558a313624c458830f61cc358630b614c258430760cc1582303604c05803,
    shiftX 83 pairs11_0 0xf45d8b916e2d4598b115e2b4558a914e294518a113e2744d89912e2544989111e2344588910e214418811,
    shiftX 83 pairs123_0 0x7caf15d2b856cad1592b055cab1552a854ca91512a053ca714d29852ca514929051ca314528850ca11412805,
    shiftX 83 pairs107_0 0xf25d4b896d2d2594b095d2b2554a894d292514a093d2724d49892d2524949091d2324548890d212414809,
    shiftX 83 pairs91_0 0xf75deb9d6fad759eb1d5fab755ea9d4fa9751ea1d3fa774de99d2fa5749e91d1fa3745e89d0fa1741e81d] : List (Strip sumRep 83))
private def rows87 := ([
    shiftX 87 pairs87_1 0x3e77bef5de7bc777eeddd7ba773ee5dc7b876fedddb7b676bed5da7b4767ecdd97b2763ec5d87b075febdd77ae75beb5d67ac757eadd57aa753ea5d47a874fe9dd37a674be95d27a4747e8dd17a2743e85d07a073fe7dcf79e73be75ce79c737e6dcd79a733e65cc79872fe5dcb79672be55ca794727e4dc9792723e45c879071fe3dc778e71be35c678c717e2dc578a713e25c478870fe1dc378670be15c2784707e0dc1782703e05c07807,
    shiftX 87 pairs79_0 0x7c2f05d0b816c2d0590b015c2b0550a814c290510a013c2704d09812c2504909011c2304508810c210410801,
    shiftX 87 pairs63_0 0xf55dab956ead559ab155eab555aa954ea9551aa153ea754da9952ea5549a9151ea3545a8950ea1541a815,
    shiftX 87 pairs47_0 0xf65dcb996f2d659cb195f2b655ca994f29651ca193f2764dc9992f25649c9191f23645c8990f21641c819,
    shiftX 87 pairs31_0 0xf35d6b8d6dad3596b0d5dab3556a8d4da93516a0d3da734d698d2da5349690d1da3345688d0da1341680d,
    shiftX 87 pairs23_1 0x3e37b6f4de5bc3776ecdd5ba3736e4dc5b836f6dcdb5b636b6d4da5b43676ccd95b23636c4d85b035f6bcd75ae35b6b4d65ac3576acd55aa3536a4d45a834f69cd35a634b694d25a434768cd15a2343684d05a033f67ccf59e33b674ce59c33766ccd59a333664cc59832f65ccb59632b654ca59432764cc9592323644c859031f63cc758e31b634c658c31762cc558a313624c458830f61cc358630b614c258430760cc1582303604c05803,
    shiftX 87 pairs15_0 0xf45d8b916e2d4598b115e2b4558a914e294518a113e2744d89912e2544989111e2344588910e214418811,
    shiftX 87 pairs127_0 0x7caf15d2b856cad1592b055cab1552a854ca91512a053ca714d29852ca514929051ca314528850ca11412805,
    shiftX 87 pairs111_0 0xf25d4b896d2d2594b095d2b2554a894d292514a093d2724d49892d2524949091d2324548890d212414809,
    shiftX 87 pairs95_0 0xf75deb9d6fad759eb1d5fab755ea9d4fa9751ea1d3fa774de99d2fa5749e91d1fa3745e89d0fa1741e81d] : List (Strip sumRep 87))
private def rows91 := ([
    shiftX 91 pairs91_1 0x3e77bef5de7bc777eeddd7ba773ee5dc7b876fedddb7b676bed5da7b4767ecdd97b2763ec5d87b075febdd77ae75beb5d67ac757eadd57aa753ea5d47a874fe9dd37a674be95d27a4747e8dd17a2743e85d07a073fe7dcf79e73be75ce79c737e6dcd79a733e65cc79872fe5dcb79672be55ca794727e4dc9792723e45c879071fe3dc778e71be35c678c717e2dc578a713e25c478870fe1dc378670be15c2784707e0dc1782703e05c07807,
    shiftX 91 pairs83_0 0x7c2f05d0b816c2d0590b015c2b0550a814c290510a013c2704d09812c2504909011c2304508810c210410801,
    shiftX 91 pairs67_0 0xf55dab956ead559ab155eab555aa954ea9551aa153ea754da9952ea5549a9151ea3545a8950ea1541a815,
    shiftX 91 pairs51_0 0xf65dcb996f2d659cb195f2b655ca994f29651ca193f2764dc9992f25649c9191f23645c8990f21641c819,
    shiftX 91 pairs35_0 0xf35d6b8d6dad3596b0d5dab3556a8d4da93516a0d3da734d698d2da5349690d1da3345688d0da1341680d,
    shiftX 91 pairs27_1 0x3e37b6f4de5bc3776ecdd5ba3736e4dc5b836f6dcdb5b636b6d4da5b43676ccd95b23636c4d85b035f6bcd75ae35b6b4d65ac3576acd55aa3536a4d45a834f69cd35a634b694d25a434768cd15a2343684d05a033f67ccf59e33b674ce59c33766ccd59a333664cc59832f65ccb59632b654ca59432764cc9592323644c859031f63cc758e31b634c658c31762cc558a313624c458830f61cc358630b614c258430760cc1582303604c05803,
    shiftX 91 pairs19_0 0xf45d8b916e2d4598b115e2b4558a914e294518a113e2744d89912e2544989111e2344588910e214418811,
    shiftX 91 pairs3_0 0x7caf15d2b856cad1592b055cab1552a854ca91512a053ca714d29852ca514929051ca314528850ca11412805,
    shiftX 91 pairs115_0 0xf25d4b896d2d2594b095d2b2554a894d292514a093d2724d49892d2524949091d2324548890d212414809,
    shiftX 91 pairs99_0 0xf75deb9d6fad759eb1d5fab755ea9d4fa9751ea1d3fa774de99d2fa5749e91d1fa3745e89d0fa1741e81d] : List (Strip sumRep 91))
private def rows95 := ([
    shiftX 95 pairs95_1 0x3e77bef5de7bc777eeddd7ba773ee5dc7b876fedddb7b676bed5da7b4767ecdd97b2763ec5d87b075febdd77ae75beb5d67ac757eadd57aa753ea5d47a874fe9dd37a674be95d27a4747e8dd17a2743e85d07a073fe7dcf79e73be75ce79c737e6dcd79a733e65cc79872fe5dcb79672be55ca794727e4dc9792723e45c879071fe3dc778e71be35c678c717e2dc578a713e25c478870fe1dc378670be15c2784707e0dc1782703e05c07807,
    shiftX 95 pairs87_0 0x7c2f05d0b816c2d0590b015c2b0550a814c290510a013c2704d09812c2504909011c2304508810c210410801,
    shiftX 95 pairs71_0 0xf55dab956ead559ab155eab555aa954ea9551aa153ea754da9952ea5549a9151ea3545a8950ea1541a815,
    shiftX 95 pairs55_0 0xf65dcb996f2d659cb195f2b655ca994f29651ca193f2764dc9992f25649c9191f23645c8990f21641c819,
    shiftX 95 pairs39_0 0xf35d6b8d6dad3596b0d5dab3556a8d4da93516a0d3da734d698d2da5349690d1da3345688d0da1341680d,
    shiftX 95 pairs31_1 0x3e37b6f4de5bc3776ecdd5ba3736e4dc5b836f6dcdb5b636b6d4da5b43676ccd95b23636c4d85b035f6bcd75ae35b6b4d65ac3576acd55aa3536a4d45a834f69cd35a634b694d25a434768cd15a2343684d05a033f67ccf59e33b674ce59c33766ccd59a333664cc59832f65ccb59632b654ca59432764cc9592323644c859031f63cc758e31b634c658c31762cc558a313624c458830f61cc358630b614c258430760cc1582303604c05803,
    shiftX 95 pairs23_0 0xf45d8b916e2d4598b115e2b4558a914e294518a113e2744d89912e2544989111e2344588910e214418811,
    shiftX 95 pairs7_0 0x7caf15d2b856cad1592b055cab1552a854ca91512a053ca714d29852ca514929051ca314528850ca11412805,
    shiftX 95 pairs119_0 0xf25d4b896d2d2594b095d2b2554a894d292514a093d2724d49892d2524949091d2324548890d212414809,
    shiftX 95 pairs103_0 0xf75deb9d6fad759eb1d5fab755ea9d4fa9751ea1d3fa774de99d2fa5749e91d1fa3745e89d0fa1741e81d] : List (Strip sumRep 95))
private def rows99 := ([
    shiftX 99 pairs99_1 0x3e77bef5de7bc777eeddd7ba773ee5dc7b876fedddb7b676bed5da7b4767ecdd97b2763ec5d87b075febdd77ae75beb5d67ac757eadd57aa753ea5d47a874fe9dd37a674be95d27a4747e8dd17a2743e85d07a073fe7dcf79e73be75ce79c737e6dcd79a733e65cc79872fe5dcb79672be55ca794727e4dc9792723e45c879071fe3dc778e71be35c678c717e2dc578a713e25c478870fe1dc378670be15c2784707e0dc1782703e05c07807,
    shiftX 99 pairs91_0 0x7c2f05d0b816c2d0590b015c2b0550a814c290510a013c2704d09812c2504909011c2304508810c210410801,
    shiftX 99 pairs75_0 0xf55dab956ead559ab155eab555aa954ea9551aa153ea754da9952ea5549a9151ea3545a8950ea1541a815,
    shiftX 99 pairs59_0 0xf65dcb996f2d659cb195f2b655ca994f29651ca193f2764dc9992f25649c9191f23645c8990f21641c819,
    shiftX 99 pairs43_0 0xf35d6b8d6dad3596b0d5dab3556a8d4da93516a0d3da734d698d2da5349690d1da3345688d0da1341680d,
    shiftX 99 pairs35_1 0x3e37b6f4de5bc3776ecdd5ba3736e4dc5b836f6dcdb5b636b6d4da5b43676ccd95b23636c4d85b035f6bcd75ae35b6b4d65ac3576acd55aa3536a4d45a834f69cd35a634b694d25a434768cd15a2343684d05a033f67ccf59e33b674ce59c33766ccd59a333664cc59832f65ccb59632b654ca59432764cc9592323644c859031f63cc758e31b634c658c31762cc558a313624c458830f61cc358630b614c258430760cc1582303604c05803,
    shiftX 99 pairs27_0 0xf45d8b916e2d4598b115e2b4558a914e294518a113e2744d89912e2544989111e2344588910e214418811,
    shiftX 99 pairs11_0 0x7caf15d2b856cad1592b055cab1552a854ca91512a053ca714d29852ca514929051ca314528850ca11412805,
    shiftX 99 pairs123_0 0xf25d4b896d2d2594b095d2b2554a894d292514a093d2724d49892d2524949091d2324548890d212414809,
    shiftX 99 pairs107_0 0xf75deb9d6fad759eb1d5fab755ea9d4fa9751ea1d3fa774de99d2fa5749e91d1fa3745e89d0fa1741e81d] : List (Strip sumRep 99))
private def rows103 := ([
    shiftX 103 pairs103_1 0x3e77bef5de7bc777eeddd7ba773ee5dc7b876fedddb7b676bed5da7b4767ecdd97b2763ec5d87b075febdd77ae75beb5d67ac757eadd57aa753ea5d47a874fe9dd37a674be95d27a4747e8dd17a2743e85d07a073fe7dcf79e73be75ce79c737e6dcd79a733e65cc79872fe5dcb79672be55ca794727e4dc9792723e45c879071fe3dc778e71be35c678c717e2dc578a713e25c478870fe1dc378670be15c2784707e0dc1782703e05c07807,
    shiftX 103 pairs95_0 0x7c2f05d0b816c2d0590b015c2b0550a814c290510a013c2704d09812c2504909011c2304508810c210410801,
    shiftX 103 pairs79_0 0xf55dab956ead559ab155eab555aa954ea9551aa153ea754da9952ea5549a9151ea3545a8950ea1541a815,
    shiftX 103 pairs63_0 0xf65dcb996f2d659cb195f2b655ca994f29651ca193f2764dc9992f25649c9191f23645c8990f21641c819,
    shiftX 103 pairs47_0 0xf35d6b8d6dad3596b0d5dab3556a8d4da93516a0d3da734d698d2da5349690d1da3345688d0da1341680d,
    shiftX 103 pairs39_1 0x3e37b6f4de5bc3776ecdd5ba3736e4dc5b836f6dcdb5b636b6d4da5b43676ccd95b23636c4d85b035f6bcd75ae35b6b4d65ac3576acd55aa3536a4d45a834f69cd35a634b694d25a434768cd15a2343684d05a033f67ccf59e33b674ce59c33766ccd59a333664cc59832f65ccb59632b654ca59432764cc9592323644c859031f63cc758e31b634c658c31762cc558a313624c458830f61cc358630b614c258430760cc1582303604c05803,
    shiftX 103 pairs31_0 0xf45d8b916e2d4598b115e2b4558a914e294518a113e2744d89912e2544989111e2344588910e214418811,
    shiftX 103 pairs15_0 0x7caf15d2b856cad1592b055cab1552a854ca91512a053ca714d29852ca514929051ca314528850ca11412805,
    shiftX 103 pairs127_0 0xf25d4b896d2d2594b095d2b2554a894d292514a093d2724d49892d2524949091d2324548890d212414809,
    shiftX 103 pairs111_0 0xf75deb9d6fad759eb1d5fab755ea9d4fa9751ea1d3fa774de99d2fa5749e91d1fa3745e89d0fa1741e81d] : List (Strip sumRep 103))
private def rows107 := ([
    shiftX 107 pairs107_1 0x3e77bef5de7bc777eeddd7ba773ee5dc7b876fedddb7b676bed5da7b4767ecdd97b2763ec5d87b075febdd77ae75beb5d67ac757eadd57aa753ea5d47a874fe9dd37a674be95d27a4747e8dd17a2743e85d07a073fe7dcf79e73be75ce79c737e6dcd79a733e65cc79872fe5dcb79672be55ca794727e4dc9792723e45c879071fe3dc778e71be35c678c717e2dc578a713e25c478870fe1dc378670be15c2784707e0dc1782703e05c07807,
    shiftX 107 pairs99_0 0x7c2f05d0b816c2d0590b015c2b0550a814c290510a013c2704d09812c2504909011c2304508810c210410801,
    shiftX 107 pairs83_0 0xf55dab956ead559ab155eab555aa954ea9551aa153ea754da9952ea5549a9151ea3545a8950ea1541a815,
    shiftX 107 pairs67_0 0xf65dcb996f2d659cb195f2b655ca994f29651ca193f2764dc9992f25649c9191f23645c8990f21641c819,
    shiftX 107 pairs51_0 0xf35d6b8d6dad3596b0d5dab3556a8d4da93516a0d3da734d698d2da5349690d1da3345688d0da1341680d,
    shiftX 107 pairs43_1 0x3e37b6f4de5bc3776ecdd5ba3736e4dc5b836f6dcdb5b636b6d4da5b43676ccd95b23636c4d85b035f6bcd75ae35b6b4d65ac3576acd55aa3536a4d45a834f69cd35a634b694d25a434768cd15a2343684d05a033f67ccf59e33b674ce59c33766ccd59a333664cc59832f65ccb59632b654ca59432764cc9592323644c859031f63cc758e31b634c658c31762cc558a313624c458830f61cc358630b614c258430760cc1582303604c05803,
    shiftX 107 pairs35_0 0xf45d8b916e2d4598b115e2b4558a914e294518a113e2744d89912e2544989111e2344588910e214418811,
    shiftX 107 pairs19_0 0x7caf15d2b856cad1592b055cab1552a854ca91512a053ca714d29852ca514929051ca314528850ca11412805,
    shiftX 107 pairs3_0 0xf25d4b896d2d2594b095d2b2554a894d292514a093d2724d49892d2524949091d2324548890d212414809,
    shiftX 107 pairs115_0 0xf75deb9d6fad759eb1d5fab755ea9d4fa9751ea1d3fa774de99d2fa5749e91d1fa3745e89d0fa1741e81d] : List (Strip sumRep 107))
private def rows111 := ([
    shiftX 111 pairs111_1 0x3e77bef5de7bc777eeddd7ba773ee5dc7b876fedddb7b676bed5da7b4767ecdd97b2763ec5d87b075febdd77ae75beb5d67ac757eadd57aa753ea5d47a874fe9dd37a674be95d27a4747e8dd17a2743e85d07a073fe7dcf79e73be75ce79c737e6dcd79a733e65cc79872fe5dcb79672be55ca794727e4dc9792723e45c879071fe3dc778e71be35c678c717e2dc578a713e25c478870fe1dc378670be15c2784707e0dc1782703e05c07807,
    shiftX 111 pairs103_0 0x7c2f05d0b816c2d0590b015c2b0550a814c290510a013c2704d09812c2504909011c2304508810c210410801,
    shiftX 111 pairs87_0 0xf55dab956ead559ab155eab555aa954ea9551aa153ea754da9952ea5549a9151ea3545a8950ea1541a815,
    shiftX 111 pairs71_0 0xf65dcb996f2d659cb195f2b655ca994f29651ca193f2764dc9992f25649c9191f23645c8990f21641c819,
    shiftX 111 pairs55_0 0xf35d6b8d6dad3596b0d5dab3556a8d4da93516a0d3da734d698d2da5349690d1da3345688d0da1341680d,
    shiftX 111 pairs47_1 0x3e37b6f4de5bc3776ecdd5ba3736e4dc5b836f6dcdb5b636b6d4da5b43676ccd95b23636c4d85b035f6bcd75ae35b6b4d65ac3576acd55aa3536a4d45a834f69cd35a634b694d25a434768cd15a2343684d05a033f67ccf59e33b674ce59c33766ccd59a333664cc59832f65ccb59632b654ca59432764cc9592323644c859031f63cc758e31b634c658c31762cc558a313624c458830f61cc358630b614c258430760cc1582303604c05803,
    shiftX 111 pairs39_0 0xf45d8b916e2d4598b115e2b4558a914e294518a113e2744d89912e2544989111e2344588910e214418811,
    shiftX 111 pairs23_0 0x7caf15d2b856cad1592b055cab1552a854ca91512a053ca714d29852ca514929051ca314528850ca11412805,
    shiftX 111 pairs7_0 0xf25d4b896d2d2594b095d2b2554a894d292514a093d2724d49892d2524949091d2324548890d212414809,
    shiftX 111 pairs119_0 0xf75deb9d6fad759eb1d5fab755ea9d4fa9751ea1d3fa774de99d2fa5749e91d1fa3745e89d0fa1741e81d] : List (Strip sumRep 111))
private def rows115 := ([
    shiftX 115 pairs115_1 0x3e77bef5de7bc777eeddd7ba773ee5dc7b876fedddb7b676bed5da7b4767ecdd97b2763ec5d87b075febdd77ae75beb5d67ac757eadd57aa753ea5d47a874fe9dd37a674be95d27a4747e8dd17a2743e85d07a073fe7dcf79e73be75ce79c737e6dcd79a733e65cc79872fe5dcb79672be55ca794727e4dc9792723e45c879071fe3dc778e71be35c678c717e2dc578a713e25c478870fe1dc378670be15c2784707e0dc1782703e05c07807,
    shiftX 115 pairs107_0 0x7c2f05d0b816c2d0590b015c2b0550a814c290510a013c2704d09812c2504909011c2304508810c210410801,
    shiftX 115 pairs91_0 0xf55dab956ead559ab155eab555aa954ea9551aa153ea754da9952ea5549a9151ea3545a8950ea1541a815,
    shiftX 115 pairs75_0 0xf65dcb996f2d659cb195f2b655ca994f29651ca193f2764dc9992f25649c9191f23645c8990f21641c819,
    shiftX 115 pairs59_0 0xf35d6b8d6dad3596b0d5dab3556a8d4da93516a0d3da734d698d2da5349690d1da3345688d0da1341680d,
    shiftX 115 pairs51_1 0x3e37b6f4de5bc3776ecdd5ba3736e4dc5b836f6dcdb5b636b6d4da5b43676ccd95b23636c4d85b035f6bcd75ae35b6b4d65ac3576acd55aa3536a4d45a834f69cd35a634b694d25a434768cd15a2343684d05a033f67ccf59e33b674ce59c33766ccd59a333664cc59832f65ccb59632b654ca59432764cc9592323644c859031f63cc758e31b634c658c31762cc558a313624c458830f61cc358630b614c258430760cc1582303604c05803,
    shiftX 115 pairs43_0 0xf45d8b916e2d4598b115e2b4558a914e294518a113e2744d89912e2544989111e2344588910e214418811,
    shiftX 115 pairs27_0 0x7caf15d2b856cad1592b055cab1552a854ca91512a053ca714d29852ca514929051ca314528850ca11412805,
    shiftX 115 pairs11_0 0xf25d4b896d2d2594b095d2b2554a894d292514a093d2724d49892d2524949091d2324548890d212414809,
    shiftX 115 pairs123_0 0xf75deb9d6fad759eb1d5fab755ea9d4fa9751ea1d3fa774de99d2fa5749e91d1fa3745e89d0fa1741e81d] : List (Strip sumRep 115))
private def rows119 := ([
    shiftX 119 pairs119_1 0x3e77bef5de7bc777eeddd7ba773ee5dc7b876fedddb7b676bed5da7b4767ecdd97b2763ec5d87b075febdd77ae75beb5d67ac757eadd57aa753ea5d47a874fe9dd37a674be95d27a4747e8dd17a2743e85d07a073fe7dcf79e73be75ce79c737e6dcd79a733e65cc79872fe5dcb79672be55ca794727e4dc9792723e45c879071fe3dc778e71be35c678c717e2dc578a713e25c478870fe1dc378670be15c2784707e0dc1782703e05c07807,
    shiftX 119 pairs111_0 0x7c2f05d0b816c2d0590b015c2b0550a814c290510a013c2704d09812c2504909011c2304508810c210410801,
    shiftX 119 pairs95_0 0xf55dab956ead559ab155eab555aa954ea9551aa153ea754da9952ea5549a9151ea3545a8950ea1541a815,
    shiftX 119 pairs79_0 0xf65dcb996f2d659cb195f2b655ca994f29651ca193f2764dc9992f25649c9191f23645c8990f21641c819,
    shiftX 119 pairs63_0 0xf35d6b8d6dad3596b0d5dab3556a8d4da93516a0d3da734d698d2da5349690d1da3345688d0da1341680d,
    shiftX 119 pairs55_1 0x3e37b6f4de5bc3776ecdd5ba3736e4dc5b836f6dcdb5b636b6d4da5b43676ccd95b23636c4d85b035f6bcd75ae35b6b4d65ac3576acd55aa3536a4d45a834f69cd35a634b694d25a434768cd15a2343684d05a033f67ccf59e33b674ce59c33766ccd59a333664cc59832f65ccb59632b654ca59432764cc9592323644c859031f63cc758e31b634c658c31762cc558a313624c458830f61cc358630b614c258430760cc1582303604c05803,
    shiftX 119 pairs47_0 0xf45d8b916e2d4598b115e2b4558a914e294518a113e2744d89912e2544989111e2344588910e214418811,
    shiftX 119 pairs31_0 0x7caf15d2b856cad1592b055cab1552a854ca91512a053ca714d29852ca514929051ca314528850ca11412805,
    shiftX 119 pairs15_0 0xf25d4b896d2d2594b095d2b2554a894d292514a093d2724d49892d2524949091d2324548890d212414809,
    shiftX 119 pairs127_0 0xf75deb9d6fad759eb1d5fab755ea9d4fa9751ea1d3fa774de99d2fa5749e91d1fa3745e89d0fa1741e81d] : List (Strip sumRep 119))
private def rows123 := ([
    shiftX 123 pairs123_1 0x3e77bef5de7bc777eeddd7ba773ee5dc7b876fedddb7b676bed5da7b4767ecdd97b2763ec5d87b075febdd77ae75beb5d67ac757eadd57aa753ea5d47a874fe9dd37a674be95d27a4747e8dd17a2743e85d07a073fe7dcf79e73be75ce79c737e6dcd79a733e65cc79872fe5dcb79672be55ca794727e4dc9792723e45c879071fe3dc778e71be35c678c717e2dc578a713e25c478870fe1dc378670be15c2784707e0dc1782703e05c07807,
    shiftX 123 pairs115_0 0x7c2f05d0b816c2d0590b015c2b0550a814c290510a013c2704d09812c2504909011c2304508810c210410801,
    shiftX 123 pairs99_0 0xf55dab956ead559ab155eab555aa954ea9551aa153ea754da9952ea5549a9151ea3545a8950ea1541a815,
    shiftX 123 pairs83_0 0xf65dcb996f2d659cb195f2b655ca994f29651ca193f2764dc9992f25649c9191f23645c8990f21641c819,
    shiftX 123 pairs67_0 0xf35d6b8d6dad3596b0d5dab3556a8d4da93516a0d3da734d698d2da5349690d1da3345688d0da1341680d,
    shiftX 123 pairs59_1 0x3e37b6f4de5bc3776ecdd5ba3736e4dc5b836f6dcdb5b636b6d4da5b43676ccd95b23636c4d85b035f6bcd75ae35b6b4d65ac3576acd55aa3536a4d45a834f69cd35a634b694d25a434768cd15a2343684d05a033f67ccf59e33b674ce59c33766ccd59a333664cc59832f65ccb59632b654ca59432764cc9592323644c859031f63cc758e31b634c658c31762cc558a313624c458830f61cc358630b614c258430760cc1582303604c05803,
    shiftX 123 pairs51_0 0xf45d8b916e2d4598b115e2b4558a914e294518a113e2744d89912e2544989111e2344588910e214418811,
    shiftX 123 pairs35_0 0x7caf15d2b856cad1592b055cab1552a854ca91512a053ca714d29852ca514929051ca314528850ca11412805,
    shiftX 123 pairs19_0 0xf25d4b896d2d2594b095d2b2554a894d292514a093d2724d49892d2524949091d2324548890d212414809,
    shiftX 123 pairs3_0 0xf75deb9d6fad759eb1d5fab755ea9d4fa9751ea1d3fa774de99d2fa5749e91d1fa3745e89d0fa1741e81d] : List (Strip sumRep 123))
private def rows127 := ([
    shiftX 127 pairs127_1 0x3e77bef5de7bc777eeddd7ba773ee5dc7b876fedddb7b676bed5da7b4767ecdd97b2763ec5d87b075febdd77ae75beb5d67ac757eadd57aa753ea5d47a874fe9dd37a674be95d27a4747e8dd17a2743e85d07a073fe7dcf79e73be75ce79c737e6dcd79a733e65cc79872fe5dcb79672be55ca794727e4dc9792723e45c879071fe3dc778e71be35c678c717e2dc578a713e25c478870fe1dc378670be15c2784707e0dc1782703e05c07807,
    shiftX 127 pairs119_0 0x7c2f05d0b816c2d0590b015c2b0550a814c290510a013c2704d09812c2504909011c2304508810c210410801,
    shiftX 127 pairs103_0 0xf55dab956ead559ab155eab555aa954ea9551aa153ea754da9952ea5549a9151ea3545a8950ea1541a815,
    shiftX 127 pairs87_0 0xf65dcb996f2d659cb195f2b655ca994f29651ca193f2764dc9992f25649c9191f23645c8990f21641c819,
    shiftX 127 pairs71_0 0xf35d6b8d6dad3596b0d5dab3556a8d4da93516a0d3da734d698d2da5349690d1da3345688d0da1341680d,
    shiftX 127 pairs63_1 0x3e37b6f4de5bc3776ecdd5ba3736e4dc5b836f6dcdb5b636b6d4da5b43676ccd95b23636c4d85b035f6bcd75ae35b6b4d65ac3576acd55aa3536a4d45a834f69cd35a634b694d25a434768cd15a2343684d05a033f67ccf59e33b674ce59c33766ccd59a333664cc59832f65ccb59632b654ca59432764cc9592323644c859031f63cc758e31b634c658c31762cc558a313624c458830f61cc358630b614c258430760cc1582303604c05803,
    shiftX 127 pairs55_0 0xf45d8b916e2d4598b115e2b4558a914e294518a113e2744d89912e2544989111e2344588910e214418811,
    shiftX 127 pairs39_0 0x7caf15d2b856cad1592b055cab1552a854ca91512a053ca714d29852ca514929051ca314528850ca11412805,
    shiftX 127 pairs23_0 0xf25d4b896d2d2594b095d2b2554a894d292514a093d2724d49892d2524949091d2324548890d212414809,
    shiftX 127 pairs7_0 0xf75deb9d6fad759eb1d5fab755ea9d4fa9751ea1d3fa774de99d2fa5749e91d1fa3745e89d0fa1741e81d] : List (Strip sumRep 127))
private def patch3 := 0x58f3403482b3267170078a6c1580ab29793000509bc968234bd358c3578323f016e11e8e200df86f628163bbbbd030b6099dc0a84b004804ef6b02c0039acee8071fd00dcc0a8e98d6d002e789960ac21b723c16548b06811fab3b9d0243958c50535071f18149d790e804a66cbba02509788901712ddd8415593c90c03dab438d258a1e48a056cca908c0948faf620b10508f400859c40500ababbe740665bde960508ce74e00ae9c042818f4932540f69dbcc00542c5f5701784efd605e9c43398093a5da080a54ae544046b750d80148cb52600c0633bae05c923d5a03c77b71e82123e06e0009d996ea299edcc6c08049bc0c047ecdb1b82b15c6e141952db18e024e0c7e2021a4003a814a449c8600872fd950537572240eaa1856ec04ea4c4080882f815c054c008fc80aecd22c8089e4f35417971144c026a383d681b347218805a923f6006ed1ac720a6d403d182192deaf005de6127e258205bae00919a08082138c2cc8004d63f2a07be8ab2e04c36e62e8223bec2a812a5c618e07d679f3501b695cc4027caa27680dede150608782872404e35cae002bc18d0e802497570e204c133d50cb530b5a01eb29dc38066a5c2a81992d948a05054610880ea344d4c114dcbba80aec640110c6b3837486bf8ea2e8127da9b5a09a8d5029013b9849185ee26fc5c137856d2c09cc4ca8208c5219e7008ea55ea015a8c71f807721ab6004037dcc8003046c9441514fb2ec0a288a9e7032a83b15865c95dab402365c2e01a084465803b65ff76040641faf014ed3f82a07830c8f200a699a1f06bf0b8134114de12760529239560b9a7bd1b00a74bf42808ae4438009f6b098304f34c6fe8569c8840c0f794fdfa1abe7708c04ee0733c02aa07d698072e5922a096cdac7f00737bf7a829f26600428cdbee3809c482a4705633586081d6c363d80dbc45ee80acc68c7c1351455ac0180c7f23c14ed0baaa08f6e7cf501649803d02ab95c57c2ec52ee4a051236fa7056135a54040bc8a7e414693e2b8159722ca6054f42a1006063e05dc12dcefd0a1124e3f2908da4d7cd805b93cf081139e497c1ade4641412030fddb812fca0224358cc68f804a1189fb0a101a3da016441296c02a2610a8084efac3d056d1006e06b98050bc0b461fc060a06b709f04884bd438138c3f8cc15bc6e0160928c95d6056a25230811346181810c942d8237ed010c2046d7541808032a9e203189da0880a1ab081500f2954ab85f7be7600150407b6e06b712d0d052512efe02b68481a002b04a7841830fa0d50b726237701a3b06c1842e62cc94041b29c1c0afd8ea0e80e94945e0013d79eda0ab66148011289700e80e9270e1801025922a0032c436105593261b8691a7e0942922323be0824a56ca14d531130022939a5740bb48b70c09c655e54098196033017b4218400f75b64be01c52d0b8023434dcd024db475502d85566380538ffe7220c838dd60a249d1b6814e9029be10971165f034d5d98384f682beb833cc3fc8c0a24a00f802129384b0009bc2bc810b1ab43426c0ce6d2018c93c9302a80e24bc0a9e303220a0e6a1f000aa8eef8046c0c7ee00af62e30a06ec0d35c0c9b6a47b014b4831b003462947818fae04370150125da00f6c904d413a16e99410fb1165402be8012a828d1837180b2223b7808726aee30d5d0d634016844c6842b223897e0784cd6940330894840eac0f80b8087a10cb00a54894bc01d093c0a8228ba22e8150cde0840aaa3f08a018e9460202ad06300002a50df2e1203284fc00949542d8085c4291c108de48d000d123985044b74e0a824d2bb8000a240f72007a8d2e6a025490c48827da525e48fddf09b805911a4d000c520dd70282a7042404e52b70809de709f70cd15f0058190813db02e4074e881830ee52b01368dee906a8808210121daf8ca0212baf5704ab65e1a809aa84dd83085b5bbc06ab0d8a4005b73d7c06123b33d414f8c605009f280daf0bdc7ce7b829816e4dc0e4543df60a9216ccc14815b2fc09244810c42adc3bf00003d22d65007d439c681fcb807b014bc212e4009727c54010a335cd9a9d90d41012659d80605c91646e016f78f6282348c3aec02aa4e8180166d9b1601939260e8530bea9c8003da165619664066904036b70681564642b4733560a5c1a447f030010289b088a672e206414e84ca2a15a915cc100d978167862e3326ac2a35e0d181a324a58304ef4b89905b5be96d004c9c15ec07c2f153801159203e8108c6657012614f3c40063240c900459244d829e09d0b813d44a3dc0a702c4b0003d91483027a22c5201030855da0a7601c3500de9166a867e2531ec08e2390b605070fd950a448de1a85b5b7199013bd3986807a4d662702208e62a06998912900bc61d9d801132306f004c85f1805c10b4cc414449bad615589334204d04f8a60108a4fd6c0bae1e9a0002f22878047c58ce9856cbb897c11a9a59200a524ac7702818b44404e946e41812b83b49e328b0be180b487feb4016fc126c4035243062050b051ee0ac98902201f5bbf1540fc84ede8069d04cc90391794cb001544e770066cf9ee80962b7c1309e771d6382869ab3f013ccc332828a28926e02b276b34867e21328c11a5a1846009d1ecf900968f47f04bbb08c8c28be14bb415cee1e80004d7d93f818f3eb71425463d83c0866d5d550248862d9090822ed640f0de12360a483586f03d62897a0124a08d600ed5ed07c0926abd9501cf297be82319b79d4318d823100a38250f30d0d3504480abc770144bf847e9e042488f580441664bd864e2cf48c1308b8bf6090ec00e514f64065c8108800dec536d2a9b00a285b41404a64a4df868917b0841238f145609c28bd07050a35a1380dac5c4f42204bc70604eb1387a0c1f3f54d819ba6bbf40f70ce5bc098ca503c018a8de2b00c5c5c52c32d121b42047f1589e0109395bb028b1271fc0c7067e80083addcdc00933c7ba0057c7701412e4f939609da7193c01185659f968c0332ec00b839f14128cfd65504ee4241280ab46f02c2d0df8a941974a8848008c8cc9980cf45058c2f1dde884093a1b23f01958ae9e05fb33d76804e5ef4e009ec5354e039601f8782658c27ac0079c3d9a0164df2d404f23d237825ca970b008a62980601a718922029c87243008546a2c413e4e008e610b1a4e403e170ea606771e825c14443b9261230857611802515a402890691b030cd843642a1819cdd04fa3146c816142e04433093a90c042714498050a0527480c846207c20da08c443a1633cb0050b06e6a802c46c18810f8e7cea063d00cf5031f77ef289d594cbcc1120b150214a06635504de3cc8c85f53961b413d496264020d0361e085b8bc90827120a13c09890f67607cee48c100c9860ea028603022808441fed6061f0309a14110855e02719f528012594fa6407ecded03050c0ae1108d545a1e40fd1b52a60734b3a87032b6d5270150bd781c142c0382a194a5d5fa014013dbc842c3dd99400744e6fa01007076a0b947960480a74583b801ea328980480b8afc012761f82841ec0e85412653daa60944761d205060d62e0204813aec0fa5c608e0a0a2583400b48c410024cab01d40258806ee066029b2603127f08986481a181412e4a0ba009f8228e10a6886a3e86471d97c42b420d0c629f43b8c604db37686825681b7f001a5d9d180294bc70d037b7a036055e1dbcac2c6de2b6e02af05de5003253b9a01369c1d000fe9aaaa40938a8070016017bb801898d2ca8f1c4e743c05b00bb3d04c7394ac001d20ed5c4ef4b35ac19fc25c06048815f170148acbbb00fadc008a045690b2f02406196e85f5b3b6980bb9edb4209748d0f002a684035807945726027f2218b6187a036840cb0400b80111301b9c1370d99a4060ebfea504104bd2680fac146b822e1f6c6a28b41a663146c548b984abc4b3980ce1cebb40812d68ae03643cf7401dcb1685811316e2d0194a139f5195187aa2063ea287240916161b629ae73073048145edb820d048a6c11b10d3de07ce5b6b004c9316a780a63e68ac1045194ae27186cada12405fd6d82630d665413a0a709a17b81c2c5239570abf02788022901334f601e09845358102bb8127402730b64100ec1cf05a005b1481f026b83e6a81c7bb205010eca4cd003680eb610b9b72a960544c1830844a1f145c086ac48f303d630159055e930cc010899816009c456c280256233a3058e01fc6c007e2784a038c74746046634d0d826e1672c801260db7e006c9ef2f02867feb1042ea62cd85035474361360f8e1001c175d2d0061305bd011c5591c60742e7862003f8963a0144b639cc0b8df722009b42b91c03db652d408b1c35460132ccb9a80812d0c0b00133b7a6860cad96b013847b84e1200e228f08cf88a2189c22e89382f65b60381906a14bf04d22fc1180e3166d2c2504546ba29c203c8404dc00c6b810dbf26d0105d33c28198c628e002cc7a6c1007c4275781344989a006fe0bee503df027568013c3f2500d84a7dce09ba14c7c092e7c306853bc0e12c10e511c0e0606f09630cc522293863f20c634030a1e88805b0d564a032078a8901cab2c79c0fc4c7d060454dbe7003007b46804e54263300b45efa56063ad7a1202e93977f89d126c9d812e8c71f6014057352026e8182c0093c361f002d20f2dc0950045a00a998002c01baa929fc42c0c2e9a50710e85e01e1800c3823e17f74812987cb200740e08a302cd1af8e06130ee9840a5d71d68068629ef504804d83c81332ebaf007ce0f86a02368033500f08587a818b84cc141224013b204f8f11c504a235c9c852ea27c2010f8a3c6a0520fec3612c319b8d01e0adf7dc07249de7e099e0283e0984824a5007342d2e00979ff1d00772232b30c1d3432181d2af47f8011927e44072e782a1085285c5301a210cba01238fa24c2375064d302497fe7601193509d80a55f9104133a82b230412203310018c2738c07842fe7e03b44c73904381191f81bc38c26c0fd41f50415fcf3075007a8580b0611ad84444a3c5c6400614802d60bb869a82849c2fab4400e4d167a093c669160abe61d3b823f230388039884690056c9dacd040942511158ea2cb0006e181d7c27f0c60b503946b69c016ebd02f4298011650057cf7c350bb758b018d11403290121c73b4a187491dab010502ba4025d8de12831a134878192c5314f00887172e024f83b574410e0d9d809541a11f086b4379002439405f423760528603cb018ae04b222a02063ea211cc2af1b1c1e096a2b84a00a2830678190bab0b0108d690d205ae782e1034467aeb01a1b96230320823b3a18ba8c136046e40e94823190274831751c24429483ccf201d180a3c02341ec56c11fc2b33c06fed6d1d02f4744a0003431eabc12509b24e059064aef0420518b282550812f446c5f62b40800bc09c049235c1a00d74060e42f24d44ca075ed0c0d021a7d872021fa9013c021de23dc05a209efb03e22e92c022e23a3b00a69e49ea17fca21a702307dc218229a255000749ff04e088a499ec0b1a7365b8642133534316472ba212aaf8d880bb6670238078c0f0cc83ce070ac024103035047e3b04f0228a473cc0801ef28206ecd6cf212b37787d064f11e10412980e0b412d6fe11504992961d812da57b502621f22ce07feb9400008a23599021386b8740018c765011580833701435e55a000040c1b41024e1414003ce8e15095c1b79602379cf4140a9cb05e20584ec4f2026e70cec81d6a668781264659660924420d902ef6410c816f192b64009e0219c29382a86c085700b99805eba582002ee030a80494f252a
private def patch7 := 0x814309ee82cf04f2d814298da66036d360f30a8c8f3098160c98630092836f9c0ad2149d802b483d4c82c914d2d848ce5c2dc0a82b049703a379d3e009fc19b8413317ac300755190960d9d0401280154e713c09b522f48060728494024c73594012ccad604140823522039d354bb0361902438031c719d015e1008bc0b104112f01059112205534b618c031926f7a02672462d14e52cd4f841e4e3220045e5c388241aad39302fb7db578279b4d18c094a572e005625d3b105833722082a69e96ec0806484000b224288705025feb504bcc02bac11090ee0c183b0780800fe9be0801e7c4c05832394dd36157918a1605820d6a886ca8450d802da6f850063f228fa00d79bc1300d3c9a7dc15214c05c050c15fbe02528175e81534ad31415d03c3102a3031e5f135e8b0c9915f4a922043088d7b0006e587d501ba7e97602871e98e845c24047207caf362d01a89a23e0044c14b742f5e2102a14c7006c005901022b00339b1f340d423e85c0ae454d5405602cccd8624820c901469731d60aa6535cb04fa600ae05beb51ba00eb073ed80a6a8b5ad0d7b284828295aca0b454c939ace37171256015830d27e00d5387cdc0ce60cc78465d20c79008d990a210d7c5d98815890c8bc1a729e128032b8b2d88237bcd13c1541281700b12134210b1c9027581214579103614259420a9e95c1005693c80f825eb750e434f02740c1984b5210035f269bd81d74452ac507caae4c094479aad0bcb7891b048ac768dc0d0a38186011af5704047f6e4d802673560e0082e5c88201ef30525085299c09021585ec980a4a42b0c0a1eb4900032c8b6bf01e30eed500ffa0a0040aa45ed7d054d26ad481e4b23b20151d2680e02e69939d0175133e3818cc55694035a463f819ccc194102d871377059205ae2c483e1c4dc076d0e855019d97c1f01cb3c195c058947f2207a10a83505741a85309de4312e415acac9621a366adfc05750685686790519a83225cb91a0112ebb1602f09060902a0a4125c0f55f5386080901482056530c3c06b90e901466e1b8e5a0a446bde10b3b4b3a805bf3b59b809481575c0668d02f404c30e34e82ad0225a411886fde22844fb08b055c36a340294a8517455285bb4201c5275a60cdb64c2580644a066834ec3b3a22778e565f01505a9bb814fbdaab000965927c01a8e532003bd816bc028422376006da589560132c1f680d073050d050bca612c04465b9902a5a701a204f4578ae0252af878c06649176c06e31282c03df8222e828fa8724014a5289fe0a8e7a8ca09f4275d60457396c642a56468cc191c70ea7143f59f440a9725913033f92238808fa8869c03ab818bb025099aa6412e1a2138000f2e43102d97954d82af84d3fc42b446f7c36a91446602ae9083d067b9d283c156c8c9c804491b9cb04f33431281d1c2d07c14953583000552dc47042d2d17e80f048e5b813e83dc7816510c1b70195902de018e4621e40239676e603e411fad03f972704027812a8f41568a2850028129d02038b233a88567c4572015844500e08f8e145a054c078aa829d8ed63c0a0a439320a047a5de055e1744104f71b7e6c00e039f742676dbeba04dc0dd308187c630c055387525802ba327b302a390008063eaff8041574620ae0996bed3004cf552dc828627f3f812ec825020abc0484603a184839822d080b88054c85f6003961a3ac05224965c81224893e014f0f4904095096a3d043e4d35482948d86ec355c3098000ce37bb415393269902978316b420125123c02be1cfb0031659d8e8a5f3240bc0f24b7e5008b6e48e0021791c6e02aa8182f0099a4197000aa9e3830a128a4fb001e8b8ecc11cc8258206364776c04f052ea00010315d38144cabba008d04bac601b99325e0d78371b2c1270c2d1001ab29c7814d650cd902073d527c015e548081aa2344981bff2ed8302869aa6ec1510b9132082af349d00675dbad81d7045cec026a37bc404af2104104e6470e3800e4a234412a977b1e0a52818a80c1d60130805894bea00f2430e5803507b38e035d7173c020ab6d7b40e5102e401582c4f0d033088856808849f24827860dcb4026b1a9d7042d5134b861733f81c25f24d04809b8b605203fb065880264a6d744041154ed4177063b20048a08d5180174993e802a8b674410fce82f2001a46bc402918b86641091dc0b0036ea3767016f91a8b81c6c0056013595aa682926cad2810258eed800ec43a87423da1ac8c15d215b731316862b0820d919bc4050d1270a07bcf7503026c8e0731067c9c10c34d0c9940389830ad202998a8b28618087b9c03de4c90209fc4b5e304b461e0a05e738b81c3061d7a0a02af234ff022f8b2d08a642eb0082e4a00a52252119cd102de8ae38028b2211ec030566eb20a1a8a8df05372d40081b712fd001081d906003872283a01699222f8261aed19c32a18d00c04bf1b4eb020a097c9829897b2a032a1859d208d477e8c0cf64c87b80664960d8316d4a49c0a3e79c9004484234e040d44587415043106c004922928050d4604001c540343c0d257d5b41a0a571b00103563ae85c9138cb40d86108d607c4ed97300c58093f85ecbdf16814f83c814039e9b763051640a2a8022289da814ec668b608fe94a4005321ac7d8132819e0c04b9656a211e9224fd005e8392e01a9bb48ac20a628bf002b32304e052832c41028988867046ee2bb740290bc340013311dce0593b6aa58072618c2609443ae6a00ea91e098081c8d1cc1019d22600a721f82e02218a8c6805120fe040356439f0045f1893e001651db280c7c5d6b0131568120134e25b94051f234a182619188d409fdd553208b2a663c00a691c18801fb69c1010547cdc61110fca8a018290062015f4493e401f4737340242c6b2a02ee4f192820dba1194530d2eb4819a6a9c9c027c858e1850c3d2a104e61fb93e09d60d1ef04d6322f6015a809db006b632ac80186487940ce8458a68a7f9396704fd5a5c041545134e70cbb59e4e00d14457580fc9de0440844b8a370cb95a60280893b7ae8b3c477392021520c4c040e36d64010945459805ae3d960093400a650109163c9822eb493ac0de4a464a09ec8c096052c03008013544f44c08ba30992055aed669035a4b57f00c0c685040ce208224261505d5100fb8fc4b01f63af3781139af84c097c881c0006f4d5b084a5c763442152400c001a064784027d8927d81c2bb57041444c09661a1e4253009267c93e0568c382b81434d50261530caedd0d1724c5f802ec6953005692a6b801ece36d100ba341bf84f93ce9dc0c4d86d86022222b8b035212199067d9d03b4147c1392000431e86512608a05381c51ebbec0595cfd7003b6bdb1803505fb57026d0e075c14001aadc0a145ecab038274ce6825f0218503440ad81805945034f048a38119007c4664a427923091a073cf685703b0766a90218183a8021d63819e069cfc529051810e3d0106c2b6e009ba248b40848d8114049a408fb0287108348121d233e008dcc60a904aa49ccc0258a953f40eb9e09f2097a9753d047d42f0c0227340218266a328da09fa1995a0cfe34c4582373181a412a95b85e280ce08ce03c64f151819440d1500d41fd864015f1b86c04586622f04983a7a9c33acd4a602798ecc56033d513718d813ba8304d641264808686fe860c3368691004533bbec129d02394077ab2e78051103435025301a8942cb60382206fedc60d04cc48076027f9820b8034db6dae4744f284b031c4a57f8121acdc3004fa143be032713543006779b3f81f1126b5400de3501406acaa2c403377da958184bbc7d81328013b209e430d55050024c638604b66464039456efa0904aad6404c949c2a01c6a17b6012c8c0bb0031e147740a40884328040889df00f41d08c809da1f55d04002495d00074287700a89845a008de1465d03e917d67016fb1cab832b471bf21406f8a2901ed8925b8021c316f40b50c166619fc114ce04de3d0390458990dac23f89f6e00a040006a04390634780453f68d0037a2e8d609926457f024886a6b010fc314d013b0c313c29fe22c68002e21db9867e80729013ec1498803c30859b038a3a76f826f1d51080db55c53e0427029c50212846ba027e8121a008b57a5da14d10c04b04d23d06b000243b61013a8b297c032d1386d083d7334f00ca44e17c13d06398c19b665d0204e12309b890943c2541308b132409d84f0bd02ec7e4a180f9350aec323d472100414dee9304ab45a9f8503a2acd80b39f5b0c06f4de5d004b13caba8153209c7c23b619314016d11d2803b573a4a826814657c1384ca8da15fa37b28117252d92004e869dbc05361bab009c45e0980aae75f0b86798a4150091da4d52036c6b75104b1190e688314365d80fbdb703c34df08c9e02ca81643818a83ac840d755d53218d43224101ab7034a8e322137dc12c91f8e819dc3486204510ad30050a3a99542c40f9dfe055cfe953145b4a6ed0c7e07bda807fa0d2e4158634b330bc664cee80c94235f4203a25986067af292208b18965680d2c393bc0e19d98b026a0cc24304d30acad096c3e756c0b10e16381446dde8204db1509181cfa13ac00fa827d6609429688113b27261f8103a70c6053808897c08ccb30ac02747b0ec00b9c420200a0092674099669cd0015a36ba7050442f1240da11358a0283029cb04dc2a2090a7304c25813846697203d5019a303fc115500062194d5846961c90808c6ab5270460400f8064e19869c1310d71c610e71148e03977227e8077c440a410a98d82405f83bb1911da017aa0271045240064e1328005fac6e78016e7e2f881e73594d0013e1c232092809de610f610fb000cfbf676006d21912a1632f702004d52902085e829390c03b21f0e602090c51a03d3634d900f6c291ac0ad5adcb0193c2adc200aa8648d81a7b2d8ac01b0bf6a417cc39ea1004c87e0602609ae1d80199eac5206d0dfd8a0caa3fc5f80fb42323812011a2a63296a7f0c007b87062006b327b380ae1f3254177685a850105275a8864b8dc6e830598d06c13fee62460b487646c865696b52412b896ac408eaa0896026a80e4d818aa5ab1428c431e7a097c64434026a7dea981adb6171404e61880e051af796e045f5520201af39e3b4109964abe089412e3704a52bcae00c3c2818c036e169980400bc2ca0b3b605268197a2ab1000a1f1bf003fd06045047d4b456808941655c0ec911cf406fc2b6d31cab136b60409c3119844620a2b607eecb44b039405364019ebb22782cad5fd04018e69b4004563caea82349157d40f75a20b601a30891004664d08d01ed3422b410e56a90a090c6e577017567b5289d7b514b028a1ea36c095401d5f02da7b6010241a4115007560a9420770d1d2803886ce9c0e5b93d22026160e1042498ffc36019282083803f3b88a40f65842da093c025710caf26e6e02058599905188813da080e692451ca03840b042442329012643eaf203270603500b28463d045aa73c280ac5c93b00752c7599040911b30848940e4c826f6088dc02eadb66d01d52a59701973a916821e09ae80192e3d15e0c114feda841fc2019c11b49f37c0822baca80cb019e660177bb93c42e21b7892152ac626e007a061a2022f02d7b00395e6bda061e772ce04055ea5201de3450680f41929d8046cfad0802607cc6fa0d43bc7b400ce0d12e0264acee5027c758d780652b9b980f4927c4a08c48fcf10b3b6dabc025601934811213a1f4020060f30031e6e2ca85493dc05c32183330a0550f24fe006183003823921531822b60a8e017f4bc8bc025027589842c3f35f4109160850111102d0101c88042802301e9590017943dec07226868f04a51046b025509f1bc20aa0a8140938548970ba902f4d00e2bda61402f20715a270aa163c00028241a822b9796c411c5088d80210e3a3600d181c43013b11dc2431192f9f2070a38aa60478146c4003e1b0c900e01a6220093c1a0d3029773ec8024691546407d9e8ae408682fe06043651c26820fab40bc2a39cfb2418fe69cdc02215495f823b1ec0784dddb009405c072ed0096c7fc5601ddb2803c0ad9d822c2918051300bf31a126819d244a1004a163d9407ccbe42c1b084535284e40edc8025f4a3e4208cc52d7e000f0359989103129e010415f82418dc25989
private def patch11 := 0x59b2363184bece12441654ad8fa0a143768903e8866aa02cd87333c07865db32054d17e3d088a9cc5c8c9ac749bc0a26600a20a606b62a01ae96cdc85e3b91a8829466480802313710208e09a8a882be9d73342335ff5fa11232ddd600eb9c63382ac0c67d80b0c9176800c30c2cb03678f65b84c1ba9ccc05e26923a179b1387f00689b28d029203096816585c8b001e93806004587b0ad020d4193ac04c65d3600916af28d04fd658748279afb68c3385af13a1b0400d5205006623101924527c0067e6997618bcfa0b505863080e02af2025280119587440686deeeb02dd0afd688fec8d7e816141aa40006f36c9703b717fb6026e2c1838144425cd207911241a05035a4ce01e9c4303c152d0e2f207b47ab4303868ce2a00454d82dc35dcbc2240a70ac849048138f708111238e94151d3d99e0a2cbd8ac03179184f8178ba7b90070a629fe1aa4375de0d2b1131b8195c7b46c4ef6250602468faeda04c94e12d84ad2fedf8162c458180ac88582a047d73ab8023a184bc408a621ce207f28b7200ae97dd4f8aa128424c0a3e558fe197edd499020a92ae2869b231654b3b02751a21f70b6b204b93875202c380c0cc336da70b21a4aa952b054748093824a1b0b28154c573900904d6de00d125dc0c02c010104009de2dc3e17fc5a73700d3980a386a026c33806ea5f9bc095692e83027b17dd902c087a24007d5616fe0842eedd904065217906b509559820f26803804a72c015018c545c8048ecc148429365698404e6d47300a014dbc9800e3aac8c0b59ebd620ad66c055037474d4b808dcc33fc1191dda240894f4517048409574844fcc8364152907a5c0157330520b358e650026c34301030f94c5840536eeedb0025976a680ab300dc40c4a36a8e08fceb070038786abc0205bf35302e2210b72051ef6ebf05553929402093439d810cdc9bde29a00469903f382a3c0165c8a35806e2145241ad41a52e006798c46001ecc7134352832376025b30c050069647b20625805c280a65de5a60930b9a26032c7bb3b02a99f62d00ade461ce05592506d002b8b72d82b21a406455b88f96a0aac59556048273a4e01118ebecc071c9d7701ac05691403bd7253481a1c4b5cc0ce94de7c2a10b701902e28ea9d82652d57500c0a11c4006dd1489f052f166f9828097c8c80e098c5d4048c95f85003696e9480da43d9b00a0952ece06d91504503e06b141092f497410144943aa015592092b016296c640195c237dc157cc98660a2cac00f04e85c6a30279abb5ac095a46a8c11b32ad560536012ec024e95aac011c1d0964127c53bb904b6435330279af317c026626cc0052b240570d4609ad101bbb76a982ac9cb5ba0ad612c2b056b026138a982294743279a7a7c0379211b7043d7982e826390ca0c3584988da07e0d5a6604fb3850881eaa42c2c25ea36410091cde0b004f55c61a00434926c41534e80261170aa781015f86f3600ef94eea8200e5c00e0892cf21b055e12e7b8443989ecc077652940169f138c9152849c6c80a0cb2084447a598a20abe36cbf282196c2900c3c9b53c05e944702177a6d72f0ca755b0a823f3764340269fed7409bebf09503564c19a0105c6379c74c86db6608007caff00763edd190694747d80d5a03bc826c2d32c204a24732d02a001e60804f25495817350989a02cb896d5818419cdb01121a83d81a608902b055b1164601b3bf37cc339143b3e039b2788a01fc8ead201893ed8fc21d5fcd6a09aac0812028b8610a014347f2e8142d39a0e06c4ceac7052e360ac80013faacc275496748003f1cdeb00eb956158574c6902815449d0e00a6455d7601129369b045c4a638007ca4c0ba026ce2f0a040a689210025967eb02e29fcb5c0aa43e0a10553196598247ad47f81225b388811072a81304ea5a2290435caa06c1385183c60a2a9985600b38194b818c9d2d6803d6462fa0a1805dfa015b8e4e605578e2e1813255fb12058f18d0c049756d0306a88552f024de518700a70750160bb765b4a829e0b555809a23926a04be94369019f93633829a1b43dc34fcce0ec15111e83314cc3152201242ded041069e297208f4da4bf0d4927a218151b8db20151ca506c0020f0add049f596eb81b33db81415248e10408d8076c401f6920110188b22bb0109963cfa29c2b480f0b62197a982a70ac0c81534558ea005c123ae0d4c1b819011c4328644eb5d9bfc092ad24280396794f7051382fe600b0e272d40253274800d3d2e254855c34dbb03421291ec0a7c5e026154a090518195b03bbc33895d9a60a168ed130092493c2021db7263c09e9a6df4177effc180105409c702a40612a833314833603e722c3b0b2d8824881c5175cd43524340d604cf17d6c047f5acfb0012bebab40e91b8cac32e25139d0307816f380dc4785a8147023354058513d46053c17a8300e6c4a7e0124d6db860a882e09402ef8967f81148c0e441135bc25000669cb7702528d29c828580b74c1410923a205cd1544614057788281f8ba66500c3e1f9d809b45e21305203e807022eb761f004024a13c063d0fc8309e352bac80d2c179541385578821862e70ae040a722c6021c38c404094e35a0610e0c07430d3d06a5f8186c3a4180af17ce18005d2586504cf5767f896e8c7db0114c74d801994969b612a58b2790425c950e41029de80806c4e564c0d2a2ce72817a42266013b9410fa02485e7940d253544d0266a4e6c813416385c09c85e9ef04ff4a61180d6c8231c05aa45106027315dd902b0844e8824c2fc52c11ec45d3609d2a342004596da5005e71f1bcc0e2ce5e3619c26b9df020e2cdc18093c735cc07fa15c1e05c6e429103997fe4201e3bbb61c06de3d9de19f29603a04dc14d0a867da383ac0275286e6060d041a708a090c7c04f846159c67da34a6a1a2a0bd80082d76d6401bac0d1c004564394a02687078604845150081ecbb358430f95848c09ea908d300287097701c3bf249c105cb95a6040c90b5f04270f76b868f19922c4e986063e078cf5cc505242786400293c3ad812c5718f208aebcddb0874435bc01ad973cbc314c44d5e099842214050113ed201e52f59e81458d80be00a508e36043b58f16023d2a979c89ddadda00a2270c79050b0c6bf864022a8cc1295719ba04051b0840cb4540a9868400561c52489d4ba09ea015c00991815228671a6900c12c5698f209fe7cccb04e749c5c02662942e80d51e23c208e2cc881026b8ac4200922c7d003458c203009a446df601b88dc598030c7f084085e319260812dcd710a1774f4f009c9c7de41099254fc072c4c31300078e68986678988080afc05ebe12a5139a8051a2364f021937121431b0735081a1e2f534050b036a9868e87331806623618a085c8ce7c030b61963803e345c1002c5a1e080374ccefe033e7fe960027b53bec0eedd9a9e01a91915400125db978497bdd9f4118d19c7e09da40da501348a0cd0221a9c8a41468808c4188ed24fb04d00bcfb80ce45d4d003ea3a8d40a165ccb701a673b5802829932f4146c151000a2e3ec370ced286c3100bc2b80812fd411d21054d1afd04fd38c230073c7204c2912280f2050892f3205160603585ac85ac9c14408901839d08403508e08d46602628937d00072153ee068cfb13804e809ccd8203a26a380f4d8dc4609968ed0c04d04a023021190fab026a4dc6c819a63c5bc037e17787808d41980c5414591c6011b1496114ea3ca0d827c9034840a995bdfa05ccfed7a0b24808430201032b184f59d1094127518c19043f6765f84e2871dc412953529c09ce329760233818e78431233d5c11ed61a8e0336eae8c010f8c615827f94019c31b400cc800d3089ef15020326f82602621140bc97ad8411770f99b0a0f20bb202710b161013987daca236f1543004694470881d7a8ba5c32a14a89e06bef889403827a22500b82aeca40c8905e0c197c924df049f1a709827282c5c412fca4b8023fc8a340035f77cb900e444c31413c8bc8f2000f12d5710848be45067f8ec07050f5573ca2618f559e0b0a71516018a9c7c506755ed47608acc18e403c17442902798f33bc297602b5809ae20d8c04aa43ab882739633ec305da69ca09d265450000e8b82d02619d355c0d85cbb8238ba9a9e108a57f31282671e040c0b4587d6254569132d08a08b23582618db6cc0ead3952e02c444769040a5cef40650a7a3080f2da337c185cb95a504b137ec884dcc1d68c12613e1ee0089140ea02923d3950225a2387c0e1535d5a08f688dcf00fc6e95a8249a9b10c2889eb43205f6c2e9b0480065160021c5325c33c07e8a2175eda19a043e1273b8160bd37100c302d648320f11cfa035561f3292519f360806d45d6c005fafe46802cb8161982658286200f9db904604f50800e003e8907c017e3f625c0e8c2ddc619ca5202c03581278200e83f878809820729207bcd7d1f09808861c0a2f2e20b01328a1a90088c5765000b92d9ae807b4176e40a720698c2676f50b002fd7e41282621e1258207e1f23e098c7745613bf70e0b02738bb0bc111d7e85005ba48b221c872d6f4008ac4323412b8eba8416c4ec115041640b28022c2df1580ae527df2197e7a4070c4b57cab8009896d90138c2612406fcd2de70b8560b190043c432300d01e59180954884a30b156cb0f808218fd480d411459408acacd390ce107836012841b170076cf1e6e007efc9ff02ea7da4202528a06e42529b7d3400690e104038b7364581edb5d2a06dd964cca1768b562803c36a6a601a42ec9a4090607a02096c0ed8104b02d8ab826a0c43040b75cbbda05e0f512802633f58c011c3e56c011f0933da14d6afad704c23224081a33b53980d75c9aa819661a57b0283786e7811c3d574012790f91602030b8f204735182181773be5c00f6da9898041703918038a7221181bcb6f5e40baddc30007bcd3c07043e5b6518086c320d01328349b8238304d2e0c226060d8183a40b3c00a9f43e2099441c2812f07b24a8159bf013402ee1814a03fedee5f047e198f00473b9d9742a00b4e3e08de92d3f02432af960165171c2c0790ca66401e2b3ef100ab247a601fbb2330c4a6df1246085c9adbc03966aeb0856b1d3bd80fc59800e08fa38dd4147c48c6e02062db5a00515ebbea09883d82d09257c6f00072124d24112132b00050cf615e090e7bcf38094b40a9001ea1503602cc2574602d07b43c00223bc8a012dca1916196c0a112049e31e8d84fd40a33809c5f9972087cacce701dd8049784b3c200202bc598c7a08c29f0af005b247a3826183305c0fe40ccf006d6232d3020b2b7958465935d1003097c5a809800547804a500caa052fbf0398113d3b24c02d0fb9a203ea64c1c01d18c3abc001893688063cebccb03401597101f78ba9e00a5d0fdd8028200f4401a27fca6807b213c8401861102401df0313b09998281806568d53dc11f04337208b0691c800131f7a184c5c054900c196dcda280cbfc0b038e5691604aabf46080948d8e1a08c0988ad043c5009c06541551dc0e55af19419204d555034c71475863a95067812bc860c6090c7f84801e34ab7c01a73267b00b893cd5a08d657dac04a115e9205f9a8973c2b616251200750015e143e54204003cc1a0980a79834e60842afce103d3606a3825787c19400799bd3608d40bdc8001982e3c85fd8df96031bcfba3c01930014404664880e00f237a8dc0a89dc2a80257030c703fa399160012893cf4053e0610607fcbc847031458932025282f35410b1332d41320f619f001f2379b85e8b183500cf9b02f8077ac6528042053c91001ec130d40829fa82a00f8ffd3804921da938877207c5430e10ab3801bd03c3702777a07c864d0f039c0841d739408d43e9a504952d63a01f530112c327c1f1be08ec770e203f45b88701401dfbb00869f700a0464af6b204890e4a8807cc0b1902be01cdd2059eee878024e4856e80f8bee348504cc042c17e6bc83e047e31a8700d33d264406a9f0ab609243350301001e5978db3b057500e959c9100672e107e0463276c9822f1b259c11ccae2a217da7d61300166e129064f04b0780d6db5936081eb0073087081002814794bbdc2d0036d8a19224a899
private def patch15 := 0xaef9563d012f4ca0480e5162e700b2a18515027196ca415c4c2584806527001c0a9a1a21f049a78449886b3b8cdc2fe61b9ce034f2cdc8004599ac604abcd64bc06b66d16600af39c2804d00276502240d3cc01328de56401a73941d021d962ca85534b80581161a64c02ab04f5e605684940a80ba40cb9c56640e1201b20430e10a01980a98443c12ba807066a18e076e7a75c04fc584f1817d49f2b4363ca80e41b2c36c5f04ce6f26386a9061808165473040057cf62d7053858e2002872d562811c5da3040072ac7a403f28701002999fe7b813fc775081b2236c73008a9be1c829197d8e411e9e1a2a11dd368b404fe4fb048018cb570c0dd1fcca401ad1be66029a8274e82b60e166814f1023900926422ed049f75421002200cf7009da5c05a2a6c811d70298401d0024a3b51280cba448e4151d211cc02569783e026daad8843588de2d202130babc05195f22a01644a517012155252a05469638c0c177c6da85a7b56bec051610d8a10c6e5f3d0baf88e8d0274b480b014e50737c07271255c052021b2209b41eadb869121a50a0ab66e57c05470b0ff84f4cc71ec0ebe0d39415228db9401da9808681dd8c2d982facd36820988dd078033172b6b801f1bbf202641adea208a652b0f056740624021b9f2c2014c92b30203052d17e00fd213e881cb4590342128f4f82090c4aaea052304b1e8298ab01200e61e64c00ac221da00246663a6824cb218240b51d95b60b062b48104d86945c82b714c4b010d4b26341ae666c55038575d4602243e80b06cc23c97416150ea100514592900021cd102c154cbab2a03292a59208589967182bf01332008024a368090ce6125053751a12028bad81cc34556c140260ec9f2009fa491cd803817cf180c0d4a6b406dd10d78157b06c62819d9d6dc812f5b409606e71744905414aa6986363bd27c4c2d166e01a62a2cab0bef49b8801ef3d27f813fd48b6e1606d4f05031d8f43e02990198183541119220a808d1210293429c685814417bc0334e57740adc5907002b08b2f601de40e64c14d9052f2017530cc502e68e6ab06740fc9c4034e18d2e2ad20992d001198c1900403d6bdc1145c0ba200c458bc105524061585cf43e2a005ed4ef12142d1a60605454683b80fa973ec01368e5cba0206723b5002a8cf208172c6a5c409f813f501a8e8988103d557b76068e81687472ed9f252190692e9501e37d76400ccbc5bcc1205ca9661960d883301348df0f01eb261c280a0e38b4e09fe5da3004e126334856f2dbcf403de5e8920994cec2414a368cb184bc49765c25c9b965804904c7a603971d1ac8256b5a2fc24365d838073cd76a40d3f3f68a010e48c5d40dfa228fa08c6eb46104996e25082688a3a000de61f1e80824fc01a10c87f563001c4bb14814694615003cf2a001110c21ddd01920fcde40f49a95040a549885b009472b8c0a45a36a142f6a088221317209c705680a80100e1b71c7c09e893f3413def5acc022e4bbbe821eba45b4110dda222000f2c4eb0b4b8a05b827325d77c0c6c1cef802ed28d2003371dbb8857b46f11c2a65e5d581793048c2003d93abb8006c5d8cc1035ef20c02832a8e502c9525a802a990d44401da4f2d204706e7940d274926402a918b0fc1285853620888ef0090010926cc0189a91cec03b1dbdec07fcf297f04da556ce8a46b1a7041359850821a0669df403101bfbc0aa29c521815785403236a7114c2019f94a3681f280dcac275e37b9a04ff0963403028ca040697a262040e688b68e07190b85303715a97d82a70ea43c27ba4b9a206e503d9b002e94a850040c9161014bcf8a0604fb1f4e3086b8274a063ba03a541324314dc13f8a236b02b984b0382139b5b9466864e13a028a9b77f00649503c00779b4e84353c890d4128e29fad019e93a2081d33f75d81518b49321a7470c8602e97d326882e305d44353843992046b2244901792c9d0823eb1f6c054c0e11f4091ed28eb041579a1b829d8c553433e4a640009a2ae963014a9366080a8c756cc0e6148dec04790963209ba7197a8cbcab9d882d89745d203d2bd34203726cf458121c83020528d6eb5c01d502e8903b08121f06582f2564351c878340353250630b9c07b9e029a0f253080ee500dc002d1f99d01b69225081d1b36a40067e3ead20a129789603f40c388027803a864127d48bfe0a0c80d70133084cb382a28b42cc551c521141340fda8e046a636e2027f27d0a4150c65176055a0f77f0cf25360f0258b151bc2b861fad80604d0ad5025f87cee022738e024062d9166024f4fce5b05233bc660006c6974401112f6f60110a6b6b0d3820e7982491d399c11dc6bd5018e2badeb0d074a045868c9f739c350836932099a31a4204296f4c182191d7afc09e131ea41a8018c9402cb88ca4025a2f43b80b8e288e629f03bdea08ac7fb45828b98557403a96bea2039c3bb9404a65f88f028d86463c0c11fbbf80a703e8a70020581ad0000c9500c33e90b2b000a50f22802e089e04004cc6074009d61a396559d14c5f03d94b168829d0ab1543428cf2da029122c7029aa7bb4a011e3ed98811c516cb80962bd48302c4878ac819a42d12011d18631e0a522952314c25ae2a007c4863ac132d2d332045f1c423007c0e5ce807cc8b1805468bba3608bad2531046e652a9828e19c34c05c23aa6c0a38688bc04816625480c8c626200fd932d5e23cd1b11e05190a2b20589c30308293a2f21005d6d2abf03493639881d3121c68253a4203605671442301b98f44781fb9d1b5c13bce531e01531f9140bb671ef5809ec744ec3360cb3c807d4ecd1903ba0f78a81c4bce678110104d1c0030e7ad611667635d8242ab472c33694709e02c6f469b03d23b7738054c850fc1074ad596027cf469b03097f4df8032a6ad90033634ae21a5616c550b00804d780a44536c005cdda5620954b8c690495490fe062e86ca804052352d41828772b60c4d6c029824695d96c1398cb350095e20a4002a189059826da7123c0f21e0a0c24951491203802cf8d0201a82a181420e40f83a2a45cfe01fa8a6aa000928ad5833f0f896204be4c76b00048f84504f02f2c740d9d4edb20a3201d0002098c80888fd3da9a05470179bc0896d602303e32a97282482f1370211e24b9001e31c4f90ce1412a3052d4454cc12796e9821866dbc5a02a888621027383d72406ca243301541104b802d186a498151a84c8804363b0d400af1a14403448182e0061b7ab740a12221a00700f7d1a083165b870a5d00b86c06e8ab6ee14d706dba02cf7a50c0244a7a72c32d5580082736f742e044d477280134364ae813ecea9280590e327603216d53682829a808c1369298da0a303941e04e344869015842a4cc0dc5e232a08f82626a015978b4602393171c833510fa700630fc980020585ad7828397a0344f11ad3e0060d060b5050d27222068099b0bc2cc5efb2406f4f9c3408818e006866023757403e5656620a0c5a85101ca8a48e80aec6800c02fa370321680fecd503e272c7e818541133813fcbe95219c657d7d14693b52286181c0a240a721c0741944849cc047212d3482888350cc10c4115500a02494ec0119229bd84f3c5624c0f1dd88f609e84394104b02d4f6001d9a2dc007ca2796605c90703400194a3a881ffb6c478124d640aa012ea4b3e048247eee006fc650340e5de410a25b10784804e22f8a50e4faab210341c2b91a28c2ac5ae04f32a27d82769a92c411587f4e8033712927002f0d5be01d7ad19bc14181b8a0190a0624000668ba6782492b32fc2515fac5c1984339cd037a1e582820b9f89f00e5dd6a62185c0ae9900152b7b80099300c1c26162916e095289179045662a0b825396d79013e4441ce03e50fd03049a52e6a067b1440b403d211b9809de50cc802a27172e02691f42f00c25d0c0819c66dc3d048a5782001f5925af40ec98845414e709cdd04ee0548f888981bdc80a3e0e9f2032adceb008038ae5e867716306433e443126083ccb93900be62b7d025f868710058d48e5608a8c24600b0d7cc9f824f8c57f40529abd92189c2aa6c01b77db08826216e5e40e3c325e6025aeca7600cf8a060040dc5035c33b48415c011c7bb5502088761800c71fad2413503e2da07180b6f20cb438ab88108bb692032a9022b018ecb1c5702464f18881900cbc680db5e097a027a54b6004034fb1c8217b193f000f9aed88006f134c100f717bb4818f3d54f410385cd360764e549e046e52aac8c64c3a5200d49045bc076c92a91018d83ac9811dc2537403550869009847e88e047e5406f04f3bfc74009d179d98093e960af00077fcfe01a705dc141258fdb0c07ceb221410ec850c084c941c6100149e3ca40812b15e701737c9098128b54a3c07a9d7c940734e58e3020d85843025f17b52010605d50e09b6248fe0437568d082242547880f89b307609be45812020284c7389abb826e0c2896ce081668b8a860b215f73f80eb3b092052b068b5e33df0b8720109854ad0202a0597046be1b06a19c60785801f35e36f823e28e32c002601bc00922879560b9439b5e82649623b804347a6b6049e96b0903716a8ef82618d154c075a02334093c8750102fa7ce16810280dd2c227a17a6a09647f01a029529394848b98fd3409560a10401ef0459f08487ab14026b8542e812c0ab2c4077cdcc8e017586256810141d37832452b85822c0a4b10044a3550f0018b89a1403ddd8ca6039cbb6dd0b814175781f9b4410811c12e2a002df0c48b023980c9902649690b432ec12ac012d6fbddd04126420b023914f7c826da0a29800df0e8150139834b10187bcc3b804c90fe5e08449eddc085a81ad106351ad77c118c6c42e014ce3e76010f86255863c25f41c1271100c8210b0716604a141e1008b0990d0811994f03a10d6b5ef40bd36ac2b81983826c027ca00ac402acf65fd09055a57901d1858b0c05021682c094c7a86900d38622780d6c1941011395e12808dca1441040e57ad282068c49c4050c3269e0664ef03a043244ef7817e178be8236cd068209923147704605343c825f0ff3a00959825500302fd5a7025978ae1844f900d34109ce144c1168d729610be0aba7824790967031d083bb003f6fe94d04b1190958027971d0c13101490417ea5d66803d667663026281002005fd725ae196204d320bf534f2e002eb19b1030c16b90209563453b083984e4f8052320af81288e401c2448ee5e5088377314021794c8b82db8e7560019af1a10043e4a2cd806c4222a0305528bcc23e10380e0a98796af82499315bc3131332a4097e0b03e041e5be67025c80a3244c5cf6d9c14a0e89f2025b7e26601c63693a8061a0c02a09561c52703be3df37004f01fd200ac9c03e621e50789a03ec5a6cb01f426a82406cdd9c1011a6f1a0502bf7b0058198b5573c0b453ad7604a4b8eab207277f0801b5164af00290e765a06dcaaa4b04ab090828015958cec0af1e026808bc2ede81bec0f739822c9ea6540d4c715a009485b0730b237308c013a2f2a4c07260297e0782cd4d70415550af8027c113fc1264d285e1714d9c7600c6832208049c1a08409adbac2a0672e5c80087a7eabf846f406494090d4dd9006ba606b400a381a78862a8627a40c19b73581702d8cab111c7d2c582440955b82f6d8b8fa086062df800f6822288614ab0234317d2580a091a4c5250ca904a1c02022cd428113436bd808a28a53508a0820078135bda2a8128c1116005d2c263d01766f51f81db1ca98411ec9eab21438c328602fd714a68237808674046dfb260027ef619b038356908808da1dc2406e9ecadc08e47e04603317142500390c7ccc11e8e982a1534aa69a02277c843848c40324c250e01016055af041d0c7727ea681683b40b400ad7ad6a03b6f456b049a1643a824e03d1c000583ae6403f4876f0
private def patch19 := 0x2e895c0d02ca812488130c67db2020cbff92052a5fe100acd8333703260565fc1abc9f811055f31ee4818448f578073e6d88200fd18e9104a5437618203c361780e52381200af079d0e01d7645bb82283ee5081648b7072032cc777e03c3824fa82c18175e41365b61ee13e13545f02e99349f06a98f5808355496bea16b6ab752025d89939855e4a056c12e1cf09e08b2fe01004cf2f55b02ba04a69c28a1efdf002acf830f0cb62b1690249bc300426482bfb40b043695a0d791d4c10267b7040c0781966da07eeffdc900dc8217401729b9e80035615d980a624023c05024f10906510aabb01055e1c2614f2e631b0c203159a816fca13a00798dff86472f02a23089b8bb4605701d1e742658967a60a1cc6c5a04325ab6689a404fe5802a5c769007744776b0339039cd02650f7b0015c4303362386e4b3709228a74881c046e1ac109141df0022b36c7f01c3477d8807a4d73a054e86544612d60f7d704a07503902c8803170033e6c19019784c2c40d7e2ba7b82912e801412fc805880916ef00b057d1ee9985b246f3840ed609bb6005b35ccc012390b1802b70d660c0e8a2c8160b143a8551a3b217e000bb4bf570091c4df821171106a3056b280b88155184ea012f9be1241b161a47113806e567018f46b6240e8c2dee20aca6ad4b0ba1886a402be94736cb355ae8b809cccfcbb0cb77024d05a023dd9c15791302831b0eb32802ba8d2f2026935d1a8075a5ba780ae66b4200559034df02b91094f01465662040ae66884703250d7c9812cb76c9032b5bca0618f4a02a20c6c44f67820b40d060211e6520a23df2d91603436b7788925425a24160c4f872060d20ce702af203d404854ce16035d0b31880a90491d004607986501a3c6c3b40b81e1d880a1aba0c8011d94adc0189c8310415e89a88406751d4821d3e4929282673006d4006a4d3c6084efec41153f45aa506a822136405144df960ac26dcfc011b71798826c34118014012f3ca00d4f82f605781a657023219bba82b19f4d3e042902aab05781e82c068a2d31340b1e39322053ac9738015d8ff058638bb12fc0d5ddad200aea188d4003d98e4d8267b470242f4e140a40816cc688052b1af0206738119e835c48991c05df1c153137489685826e9209f020e9d263a07d6fc18b05523e25d8d471e3e402878ac75a03e40a3b90c6b75c5602b594004413e5582f203ed2bc4203d44a18900f74717e008d515f1e0830fcc1c02fb8b4c30448c479b80fdd4ddc20952cf9620a11063d90141c8b4440f8a07192052d209350536266de01e54200d80e261e1a202ef08a8f0831956a7026331b4c809d2124a413df2751f0af86c37582293ba214150d07808194ed749704576012480ada3ce5c4825c7606273afb5e0055c2b43581214458902be9db54205ae60b820832920db80451ceeb02fdd9ece40844f54e405030791780dba7be0435905b84805b31e05004db2af2c82113c74e00cba1bb340244e6b0d0d34004df8261b2b2c414654111a056d18586043e78630827b28161833bd708fa143ae66f2055a1367801c2a5bc8c1560561f6013065fae02ea8d46e82ae8fc0f410d434e001aaa5745d029a7715c82339bcafc140938ac40ab64481501cb944438aa29ae34c08b997e5a0860956c002f28d61702769228e81045f084006ac20b650ce21972885f69e6c201189cc8ee0a588aca0052f2a6c880eac9b31c081a1fc580986c2d1105254288f069aa0812823c225c800012c6750054d0de9380854349880d05ce50a022ef02e4086f8f0ec8678ac12b012acb1d0208d46b2b604de5cc5680ed44a868093e39ac8190414aba01f29246f02712e306000e118f2405f917c82040a7b81f01e540422033c42545e0720e325d03de22f90865ab232e00e8a0c896041723c790d5304814068427e1b010691459e0a8c58c13018d91e938c55ca41c426c953eca2a8062c4e017a13bd386a3105328213a4e1d80a5e55d4903d458f5d01edaa2b1c0c26290be0033268fe05470967080cfc6374400d9506de057e73f69050c25ae70020470730019e19ca2085cc822404c354ecc811ec7743007ea3aab807a4f456f002a92a89864ab095ec0ed5485c2067620b5c0be37b4818674a76540045635b8e1a2e2fdb6041577663827406188880964825009ec4a5f60874938058072c5b7cc03a64d07029c8ac89005401946401e6b9a7b80922302dc00790d24305380008e021d29f9c0106d77cb219f09f076044e7102305744216f0118c57d7201bcf82ad03cd6ff078a9810946c08a83e71c081a732db01756878d869d0343b0006a1dc6012fa1b79d03e06a91804634706980ace2f87209e642df104ae60e4d026606b90027fe3c9d409f49ac10040905d7c026919b8380ed5d9b9609e89e42e021e8b8c104634834f814c4aa91016270f8710c0f76e1b0012c930bc007a4983207b4746f404f04f8010241957a10348cb720e1726af6cf0acd832e7826b10b8700edd2e5c408aec6dc101d920dc701b2c1a0202c3892eae06230e888042f702940dc5b449e80ca870ea207a6f4ce1014029bc9027a9f45b801a247012179cc626902af856d201c036e94c14b0069f8048eb0f3104f549260014dac0c842a222e86802e72085c00a65a1a50225b720281444b02961a366cc10039276aea000b1b0e280f35eb8fe07e0e19a603885c95b06269eda3414c0209140243208ba04036e0d7805348628c12b0f9c240a3e6203004004016200f385fe240958b06e409cc7bd8b04da450bd822636724813b52b8ce19cc611c0002b7c549021d29195047e23790c040e9535605221f27381e51f3b980cce0ba0800f1208b409918c2b606821fc24851b8a250c05fb0c89f02e85a57e0205ba201c11399eaac0936a899f10d78fe5701dabdb29c00f5e854206eaebdec031e165a500444820642be9db482097a85dcb09498f81b066e9de670143cc71c42a4c2487a0506092c000b54780d014983a0b8196ab1c1801fe8071889f28d5bc0324921bf40a3a01ceb048d03f338585c271c00c361384e00ed1eca209628e84a01f53ae2700c9a0e014095eb2808008a3cbbb8268a624044532379a218a8d1c9501658e41b82490b195c89c10269800d2ba7300386778cd06222e97600d6082e5006d4453200cc550c4c00d542979408722d098063ccc29f040267ce6086cbc7a5002361c3c00665028b304ab56c56005f47123825053969c06310192e0c643852e04c84386f4051e368c0096ea3ce904fa3a20a0069c7023c32e4834101a082653804326c22d8019c7208412d95006e1740986c5032055d71812744d0c01039c10a40284d72e4050f06c6f026a9b362c0b7e1119e0468fd219008d8c298018b251c189410b791c00871c02704823471c013e43447c059a338e403511650005130e400850dbd1950144c2a02c097432202050219e8f0833122dfc14440811a0880d2c5608065939904e4b4eb7430c9733c20a103c8d304b35265206791b336822e5aedc80273081f7008166f7e0277160510009635906180acb5c501f18ac03018b3968b4061230878046b12c070afa2ad9a8269a2c31402ec9fef209e03ed5403ac67b0e00114633780edd0bd8819c08201c01c08ae4201dab5b79c0b5d805921a120e89d0c16463398075321c0413cc1daa202ef164b804824d0da022919a98410d55abf009e660ca110aa269ba865e0ef77004c61f30405130c01904ed10ea7820b33b5704371fa47213eee967c04cb03ae0027f85732411bca3c9210ff180860bc972a7e81e3ba30c42355b459a05301534e02dc81c7705bc0a7c20010d07eb20664f655c0b3260d4a01c3148be002aa2e13c18ceba8f9013f8ae448a4d1e67283291468801541074ec0bd571a6285fdb7125013fc3f812057eadee90cf12406c08fd32eb5853bcb7054045b0f0650c8343ae985b33c448006611668601eeb8f1101656a76605e22da9180359f347e053d0840e0ccc416358a062d47e4105431d461529074d000cd5cf878d5cc171e00dc8f45c2087aa71e10235826c189b1082c2012f9180d80986848ba0039153b802448c787028e0eae7a02a50fd2809008a20280c72b7c5011ec3845e071a00af102d529d95007fbe58c00771f3416196872d6501d2359a6024fa7018c0a720b84417e8082b1081c62579017ab8b85c1110824c6071ae890502bc8181b09563e6654320cd0bda0900ab04502b3786f08106c320ac100005d4803550d4ff045f1fb2004dca48cb426290767c09ce3c02f02227f2db827486120012493e8720864c6077097688213824191781033947481801d9110b4091a8884200d9c176100e09d0a0409ce09c69029f778f7851a3f16e0048a0eb280514fe55404bd18ec18203b3a34007b4f3e6e0238ca6d6045b09d2104e4c2d3a80849c6cc806fc29ee90c0b66272849144020410559806a049f064b8093e87c2880e3bbc8dc136c8190218d8ac09d09e185c0881483e0658044209b4c0924361df034a78a2601d7b870a411942bc581644f50a104da1da0d8633aaf2c00f150650e09aa2eccf0c196420609c3b9c01432252b1c003330c02903dc6b4058028337b180c3d844e00740dfce403976e0a5817aa6bb3c12a10112204a50446714a207ad5824403e78c04b15261217389a27800a3840ae8479addbcc637d33e4000b7079680067826c88075be77e412f89123618a8adcd50318758b78141c0310423ad6ede402eb0417102bc736f800e1bee70029b6029522130dd68f20ed56981823a1d46d40d3dc7ad208d6a5c0404ca2541e80b542d170265572dc20604b3694009783ea48192b338bc119130a9c08e0a044a00a0864008195bc00040912058b013c63f73f0a6169539026687c0f401fda1d6206e6a1e79048d46e1b826401e3080b41e628a0776d7cb902b77d81e8545bf90a43089781ae0500fec2401f604d9f816c3de21c000e01b4809203b1aa095284e36887f42c02c0306131d8088ab0c6f0be44931c0247a221fc0c2450e00080692e1104bb1e4720063bf071c04517d5a806dce090f047e0e2e700eb0afcf00f9541c0e157ef0d5608b03f596064f01e5d42fd1900a2003872b3500f53399c8228a9037427fe060c807eec1d091b960555d826003514007e16959845e48cecb04b22784b05cb36e1a42ef57cb6e00c8f65ec02237dca00479a99be408add13fe06589da9504b31526c01fd30f0d80a40876260024dda7003ed506f602540c24640f959183e085299d9c01aa52b7582500be4e40201cf47a086668e010445426d38a5300c48432c87784a28b629dee03b254f07020f2cf32805d60981609485d01d031f0017482558f23282850f1e1a0464e3e0e00658381c809340749c05ee0320801fb05c8b0b167583386428aa62c0df9b8066075ebadc1048c3a83b82439c639025be0786c040ef498d14b10041180133b285c0c6dd116e06588a6a60077699448626a7924c0f659005e046c4031c000a81c79856f3985d402b969daa00f09b2ff0bac5ded9800d4150f01125361b609464089c14125aa2f81939a7b1009fd52d60056ef280808ea0ad9c863707e6b404560594e16ca9fe58023c782c3017c3a24042c9157cc802c0c3ea402ee0d577013ebd71ec1210e38700564e85730c3507b06824e91c14412940d88603868bef9024064d3302349026684e9c86d14094414c5e09e97da6c818e3804c008ecd1e02061e556d000c070d1b007db3c9fc09ddd7ad21432b9a9800967051d02102565b80989da2d0004d01c4c
private def patch23 := 0x2b19b7e5a0625280ad0d464aecd06c29d02ec093636c9209ce4e2ad044b792e681de4601b8200e6fa4e018e1e3e5044d015998539ca765c0ae65c056005b2f1d602f59504080fccc94ec5159efae0156ec276002b98faf684274cc6400d3e4417601e4fcb09087392f1906b52144a0150d10b8809a4dd8e303971a3c0817dc08a4c1668470b01a9e9bd2b01839ba0e017c3aabbc2e043bf12031031fda09772efe981bb47904812f5ca87a031d25e10058c2e22000774c8608001a6c24e01352adf204b770a9381bc895e240e31126c016352549914e76a86500a91fff1015dca2ace044d275ca018b675b600ef4739180a0115f400afe4e13400d4941030117cc525c55314412402c731563017a97ebd81b5a5ad70119d7751c08c4f982403ab291b602be82856404de1d55804e4b4b7505862bc29811c3e5b901205e28f208d4f6c1c08a595ce8029389490c0ea9e14da09be4529f0040787900557caa09801f8b8fa20af05651e044c35986004bcc559c44ba6a10a25d32680303e62e9a50063c38ab435a0e7a2a216135c6d05582e8d284a99e7efc15fc2c2481a6a6e5ee025f6cb9982a38d97d411c5e68e83749148b2056d1eaba068f1f381c0c1a441fa0834e6e2b010e91b0b8273161a1c22e253ba20690f0aa001ea631b302b2a050b41389a38280afa584270c3b61f478d9b3d1a6014840247e3846ff101051d58289829300e8d415113a12c04012fc720174599c48eab8297080cb5a6e08084ef619102cb44bc3828b2e801432c1bb9f80b0a1281f02cd4ebba02862357e80a9a5102c2024a6f9c052d2490982b919b11014bd5503408def144f00a161dbb02064120fc14056aac807171252d09e496a8f8649a48a7851b9d5a9013c64dfbf13378d49580428b6f4014791db801476487b605732f02a027cb0934c35fc0b9360ade3093809a6547c6826720d9ac145076c801aea3490102508354781c145628c1315b00702146b938215563d28882bd89e2d813cd82a16015e5e7c5002095ec909c14532ec40204d79c00a2fd6e4042a7e26302ae9f4004350517a54075b0917300c0928f3828988090052955dc8029089f28d00889942586113b971409fdd55da24621d3b70d443cab38222bd831c35dc0318603451a62e05791280501e4a19cb035d87309a1a7e900ec02d19106c828c1dc7c0116982cbc163233f8a010e85b4d86840e3914136185ab00a9c7b106012f94ac602999fe618090a47ae80aa48084203a282eca8635b7f65c2349b767607fb0283202609422b00b1aa5e1c254a0cd5203b52cc130d451d0d8000f33ed50757451aac0a4838e0603737434480de29ee0813fd72916164d10dad037f06db401a63f98c04896353e8022b2f48904e24cb00022fb9f5000eb1e7c380a6475d8a02c48d8bc92423920a015b42a134044b29092019a91ed604a34b72b44a5dca5d20a1caf84904007f46782a21c24fc0801db5da08a2de5c3089297a0381ebbf65e80eda1509e02fd03aa709fb6bf9385878c7e0c359c7f8e609e6622370c79710880aa69df2002812501e018127130c05433f46980a04966641129c93241ab8464fb099e92abf026e3131782fb60195a145725cff05632281582213079680ae8387280791044fe00704e7c80148326c9c1509008b003932a42b048370060027d9df8001520c424c160d159570d1d15afb02213c117834ccc03181a26a5c0f055d248378c41caf3b805c2549ac04f31c57c0c487761281d141057c12f56ab7a17b651b2c00b58e30181d108bd3432fcd3cd617ceb7ebb043977a76866db0609c2ba62e2a02a9032d5f042f77a8e01f1b14a6c100d135e002ed2a84f0b9485a3585dd3fe57c13697d95e0864f08c20c0049f71829d9e92f4043a568d60a2a4c9e8092d94c7481cc829d30136925bde1930d48dd00d01a3da0dd0bbe85406ca39b8803ec92f7e03ce768f902a095d49455183aa980218f2edc0535022cb865430761409163235e044ed131d04636030c84b8bdab1813843f498069911428054632a0a80b5c5f8000605bce1e072f084790ce42911985513a5aec0d8a181f80a826649b010e493c482a099922c13d55a8280494c9b23026859ba205fbbe42900eb9bc4b203f32153104296012c0aa415b0dc0c659c5be01b32942104ef1d512828e84d7243444983a40a1c990a8054d0da6481febc156c043a5103c01171163b020a91c0409e3ab9b30314dc797e09b46ce1b046b6f41f81c8afdb140de5e740801ba493a702be7a53b01c7a24c644a09e652407822672b14d25c059828aa3e2380b7e1cb28097a89615054b02829860933c89c0261dc5bc09f09116309389247e867c8e97f80a38ac6fa0176f26cd148a32143828a23d08011a59c32609b446e2f0aa5892c40821302d241009e785a17c8a76bc00a4916a3011c4635e054f0689fa0814cb6380b9481a5f829e11c31015046e94a09ce2161f0ca30b3400aa305f0803434d7b0a09e0929650adc32bb2048bc9710c025e4c8ea02ead171d132887c3302a08e61203455011ee015cb635504860b14d827324561447364297c106d24102000f2f5cd821cac994c1448f6a40063e48759045b06560029e8f712011b17bbb80a764246d0ca760e7980ad47959812359b16010723bfa102288f40a0582088d8c10158d4820536ae32d0d3d06e3a823e2e57280792400e806850ac1512c88a8218a9d8790303470ee8a802e5218c1018d882ff854d138dc81099d086610912093b00218f4b480b012ae5403ede257a13f66c37d042653b38864eb140181488c796a13b51b92d0ad688c68866403f8d0064e2c36208d2c25a702a12f1b381a4849d1c0f59e993c0998af02a095f8bed18270a1962c07d63b85002f5200b702aa89e710163c4b280036d566ac0a622f4140cbb4c4d6829610b1f032399006e18fa64273003d591a682718907e02e45fa1a82850e401912e46516a85edab7a5c004e4405e05511445e04e7010f7823da8881c03d242860083ed7996049860c550121167dd00c19f8bbe01bf0e20d0a03864f18021c8526c14b84081a07feec028027b429a980b2c338200ecdf202219827cde405053e25f867e20939c136d4093208389de7e0159255c581c03f63940c8e1215203a7179560a588be020609b337b02406401080448f0e8600ee8dca7822e9e59d413713818c0800bea3f001084718054a4345c810256ec9a0a4e3483004fc2a8bf01de3d707800fa408080615098d7051915e8c041c47c32c0108c9f0a06f8fdcac01908d88301c2925c742c9e03aa602051ec6503001f5a6006f3d9a34119119c8c010f1e8bb04aa56c9206829d60ac11b98ea16092c9d1c80be77605680a8a65d6423f21541e08a2d482e03c6704e301884134c06dd1f5a2609969c10804cf15cfe05c327bb540085246c8358b0e498049d5cc250570370a34147c3d0d609a49d85308c96bf7880b04644a82b661798223b6faa530bf47443f0046478088082e2c9ca0a040216604c2440c88082c7322011d52442a01cb1d4150b832458a81cb8b1c442e05a7c9219de0fda3017a03fc18287160198064a2fa32279a886c404306d21201ef9c5b3c21722b304079ae755101270f1c280ffc2176431959501c19c2461ae047f528dd81164236f00049b85be16baf4d7d041a6a6af805d47021400da1c3b6115ad0afb04f53c01c028b0151442f717c48609c88845804835f4158273a1120407013a68412d5194bd146f373260582325aac11559b00410be40b81042160aec84f8b3bb9027962c8d00590dae88029684e9c01faa1ea78133d0428e1440eee6b02e955579005cc6a1b028f2221b6057d094df015545dab010f43d4f011ed32bae19a6389bd1221890670083465168055e3087209625e1e30c9458c31022233a0800a19ef40e01590421415021166f81fc9b9ab00a788e698063b008a000806d76905dda84a506e6104daa117b180c102b084668026d93160405c99edcc2626f31be049252e9c85f68b3b3407062a02207c09d67e0ba56eede828010614c13f892816065a18f2804d84180f027c916340020a143ac06667eb0304e0244b4063580f97c0c986065003f91248004815aa48827f0d9254062a15b44085cd104a04ca26ece014742824c12fc5539a0866ce85208a08b63d8194220be00565e64bc096c025df03367d26186520438002cf9bbc2e047e68b4802f07e6a101de91ab64061e229fe066cf750d02377e2f20265211080116952b3c1262bf700002e75345002845700813480eb0c03fc8273d0067335b1000742c69803004a6de0788d49a904e91c67c067a8371342eb1d091e0758e8c3c007888899820d33b38c52341642c289cc04ab047c1911501dd257a3c139c0421e08f6b041901d041b9f026180868c119c8d47804270a90d04cb268b1009bb26b8810994440a0314ddaa104684a8de82572470d8015626942063ef84d904105c2e3065b2261540ca9f1014199a3c95d0c8450a8381a5bd119024b138e580878c10e603f7632ca824b1fe60c31b1628ea07ced948c0a204c78b82571cd54808b1d049815bcfc0fd23a272e4c0104c2e01802343d6ca19b01bd1900d588a3a0642a900b0251e17a7608b2b687d04823deda025c1f42d00046152d81816a9df704e01544a024ea2445c321c42bfc02a704da0041a594db05f391fa8c4774c568809100cdfa026e6bd3a8464c3e2e00d15df9d00892b51090cde0344e02023303b809ce088c810630a55e03724e74c8128c0450c0d09e387a00571043902fc750dd0581bdf2bc2b91f12100294e826704964a22100ba26cc746809dd444051ad526d04dc0ea0504f1c075fc25a5b852400690896f010b2f5a78236aa41dc2d39cdac4071a42ad3007586286014d1f0c340f25b40e807d4d288602258344080bd367a4c1041918c4058abb6a103bb6d26e824f92566c253e190ee0672512f2031f5d53d04b5c2f23c128c6d3381786d5d17025f810638024b05b84112d629b608c68e5950478436bc01b5aaa9d005a5f4bc604fc9d6ec04894b21601a039c57810fcc4456199615cef042a2ab2702539fa19c020421eb00804cac2500858626385f3b3f2ec0ac1f98a00680ee45404a6074c682638643c4086e0a0e6069c3a6e90c0b4750f020a9e68e00135d24ae01930a8df03877143481b0b5a6e809a1fd1ca087cb14e3008d834a481fb1c996c0e89a1afa358cdf20709337eed901dc27c91812640eb3a09088ecb40cc222a1909f530d5400f1928c9e17febfd3300df00ba79081ad8ba024261410c1830a4db103f744d18089a816d2832ec9900609445ed1a03587344e8a5f8f40140e7db594029267f4940bab13d5802351337702ddda1b58097e328610c9b39e5b801440b5a00939fe8580220f35fe085780eb984dfbee62011e5220c610642e34904794881d80e23e16a80875395dc292c375770cb720a3f0588a22b0c05b9becbe065ceb41201dd6c7340074c124a0020df23a2055ef7c4003842b9598925876c9c03de02abe0392bcabe012283a0802002fa39c0ac44261e076aad60501c06f52781543169ac493438e4804b22972102457e46401b39b1ac44395ce47c196c2dc4a00bf2299f81c6b6b1a0300181014173ed1d230468214e60a30a105680b046d60a057e822df047a42461017eb8a62c2d8dbb9fe090e4e16d021955567863ea161302fd4b1ca81740d48c20b2c365640108bf82fc0289e1bfa01ee0233f048a120bd0415b8694c028e0425606d0a5a5313fa44f0481fb2fa328122038afc08f66f93408048303480f73ad7b011f81c334057a293030a3777ed1853fa3ab7805c57a574166e4f6ce01dd7151182072d82b412887f97407ac9f9f312ca0e57e813e3dc20407d407e50087c9694209ea51d6d061c81883831812186634a2f941201d47f81782438d955411c04bb440456dce200b7f09b570509bef1dc32681c20604ec8d6d90398676850533acfa6c31dc7baf609026f4950c185666880ab3fd3943081588e0152ee1dc30277704ef0222a2d504034871e620926304f9006913b9a020b2646080ccd464cc116268f21049e0aa4381c734b1d811acbeab805bce6534007f81037864c09f31011a80db3816788aa8b02ec185728033281bac62fde637806bed115d047a38e298413bb77ac2695f81c4290a62c72
private def patch27 := 0x8329c68180d84de208106a08ac608950248719509c83605dbc6123c12ddd309803cd1ba6004ed644c90114cd00cc1338a05861835098b100a76d9b182482e09f010d0a0e6c0a00cdcce08009aea402c81432f821be709be136929de304da67ac480938a0f7c0ff8346b00a62a1d9404167c0f205618a0ee013a912cd407a1140041170893508249b208fc145160b4816050ba5803858de5c81244c70d80b0919f2c07eceee4504ea6b04101534ab46429553c7321b300144f026d289df009ccc065427d4f0f7a0adc8744e019e7219e8145af5da01638919060100fa30a02d75bdb006ac963718343d8a8e8072f069fe01d69849f80c7cd42b8009d117821a245be5700c30cfee06c415a17c07f25da9001025bfd40cd157116826d262958750535292021ce4341008f8d935826836f17816404088403c0eb31f00a31ddec000dcd245c3301b0a9613e13207105723a05c0692add0ec34e4bdc0001b324e150336906428023cda0604682641f607451602d02fe84b27007b49f7b400aa553a40b00315080d4e15af282333a4670220d70f18070a8ef5102f28133d04bdcce1741359a89b001d52162902fc6cd8481b043e708153cedaf81127261fb05782de5300d54529b809fa560a40a18bd8af0cc96c83c049acbd54c0cf62fae21a34b48d803dc7711e04811bbf0811119a4c600f442bcf0d5148610020dbb07e405da55b280a44a59480d7c02e7a01be44b5200d22390c81ad6678db03768ac8580a9a71e8008925b0e20005328e5011788b4406be8ae2cc00b1be680104702ad3048d73e5086ac9e93e815f81612415109678403a688c3c82b68e04d035ec79850010a61bc4030d9004881ad45155c11154358805af24055028454db784d4319d842ca80df140992d3c9d0443778b8811bcad1e02451796ee29dc9e9f004ee6320002b910b30003020d57013672d4fd015b9787881e821dca02fdcbde5c08722cf15039688e2a827131a3ac1598cc8b015a3214f2011d217e201a83df978078dd06180130d7f46024d4dfc086b08c553c5508b234e122930821005d63fb200c04bc1840b8966e8e2aac63d2f055e2c08b852dc954b415a08f9c803f4083b801a59647501f9a63bf034f0393a815a51bd6b033f8c45c8997c416a84a79f1d4a1756a07170d085a24a806a4c00c80b66411460ac400d3602bb403c001bdb6cac828c2511800ace148ff0d4c200c2029ba5203c0335d9e120962b020d050d22f1204c848970c29624e0bc37c2a6aec025e7c15982a311f6241434f13ce008f2f081034e227b7821d07fc206752560d807c8a7ae6084838fd8014549004054251637803927df9d017f1d9db8665a188fc2b1df6cf207010e0e205651802082b381707008d89e7442acc0f07103208bc6d8074424a3834b12792209bac24780a0a27bd304874ae39434dd150442878d520b004b005de8e981236d413098ea2635d665379056014850065432d54c05995b6e607e29bee502b48e689015cc4b71403e5abe680878e1da804df5f80c829b2171d00bd23512808a0c323700dc934b48128c8e2c80d69e8c7e09bcacd8201e693e388a7bacb09808121d4780344e72fc0aaf303c181dba1dc600476560342ab23c8070be47a0ca01dcb1caac15588b0560ab232c6500a979f6e80a9c98500227a5688207ecfbc4d033f830e00243a4e9a00c69f84601a945e86401ee145d286ac087000549cec2940277245600c4316975068924a45809c21743407defb80a04b46543e89c8c222540dee1122201a0a57780523334bf0011bbaba04ef069e660a528586c04dc486ed0d730e1de40545ebd8a04d91fc8a14f7380f3021ca33ad40b36193a2020d235660283461b486a907407013556f9d2182ce15c7002c94a2b046445e8181068e15cc0a92370d21c4972a77010d4814482a3635242088264ad1254d1743a82830e57c00f25a94c20a963b06b002738fce089bc983a80a2e3a8d00912d6038010273d7a06253317b812fcd2c90198aba5110ac6131be81c6c1c18805761fc62058ecaefc0ad58c23a01b5b7c9e41440c634e11865f7a10454680e005ed3e73b44ab000704142ee9ece14d43d904011b4820dc14c4e105e191cd24730d42260308543c710b01334d9448079a99ee1053d28a48019f1e1d000e120d098179c527170a33787540192a03d042e99b74a404e6d0efc08af5dfa70ea08bf2c023b61c472074eff0f90cf7310ea0094c7d5c00c6de2c90099c82df308819322a81e1bf12801500760060998b50ca04be3711805f5bce3f40a323507615b0f3a5e0cd858a15829807f4f82ab554664161d1143102fd7314400c5459748262e468080982ba88802228dc9601cd3de63c2fd9b4bf406c307cb5016e6958b05394505e431f4ef4e8016925073013e85d1c01d6be2530120948c28016524c4600488d8d681b440850823a52cee802372400503e40e985801948b4002b315364c06f6afedc23c65535e061d1e3ab42f61ee07c082a37ee9087f13dcf807035bc380055116fe0310e6ed60ce648eab025c9748d811dc27d382956909fb221a7e132829a8262d005f637ac80a6e28400053808a10060fb894f012f499c7205fc4f35802de860b20c87c843c831499faf6067cf49ff009a70f7706928324d800add05b605bb0c15f00bd892fc0080c8a0e0107d9f3c40a3c684a00aba81ef28236a7c8bc13c8b737811dafb68b020e8bea9002b43d84000c24506008fcb8da204162636c0c78c5a6dc02d64389200422479802438c464829608529013a11c254014d2185102c074b3d06929420b80299f351a0824dbd8601c27b14286950df1242fd103d8e061c4af4c01d40c5c4012ba6cd0c000e3f9b800f4a2b5b0496588be00c7b1dc6003d41e726054d12c9903e17648a8173181d3834a06488807603931008e4825238e1b0adafc1210184f010bab374304df2d8e58024c5071c03c23b20c24551901504023d15f8207b9a0f80da42ee600a441b4cf01234a5b185d03d845c05063c9100990699e603268400a066729118813d0f8a2c079ed1e1c0c2050f3401c53e939c12056faea11431e8c30a038b49081bb307a680abe1ca200786ebd5c00a98ee6e862caee6f00e09af48a0a0a67cf90cfb3ea4e868e04238c08ee2725009b89944603227fcb8825c93b85013ec4a31c054f0818b0b7529d8e098ec1e06c0f05e396a053b0fce4188d874f6068f8a115c4f4c7dde801b91e05c11df8bc80828499c24c02223c87014c912cdc0469646728a8814d2c80b15606020a303c08e04835a4b3827d9b33f01159a185a05130cd450c995a07f046db4dbe40dbc97e38092aba418050001cb2828c07b2980f0497dea20bf1796110848da7b008e025e18008229b1c09da5cd6908f2880e1827118a6140a961e05e08d6b65900b017491c01fda32a70319d8d1b204c4cf6d201b84d7a3026c8367380f442e5de09060be5c00c72a1be814342b528340cc185015430399f05131422000bb4574d03438061b60882d303a00628d84301b6be728413e4a82260a144743d0d042ba0c023aafe2e009ba0db24031f1840004326907d868482f3800df87d61c0846d1548047654ad001b22fba404dd13b598198a928fa02ce84659015241b54031d06a4bc12411947402711e5ad00b00ddde01310deb3c028a5af71091f846f402850a80942d6df58dc02c117c7c0d042163e000d4317300ef9d31e62a121040203b4728b1805a4641c407c948e52096c9ec3500388ca09065e9fe5c423362ca145826d988703ce742080664169690135d0197808920328502418802685f5a659e82f25b930c3620eb9f604d12a4c482670136dc12a0e1b88153b035630be158324866698c5d81338f5a3604d70813f034b788bb025a8ec77431357c282133911d0504fe0cc3600a41add8009ee1516009e6388ea099d259b3027915509c13449030819a66cd2803e36d89b810b4400340d45ef92802751509a0b94776378614b411442f15bdaa000eb154d003a574483866a9ee01c0eb0b7db00524ece2603047bab60a3cace06413787328604290e8230097241b5813c3b78980ef92b51a198c2a99804b83e89801f6b6f0903315050341720996a408f489e13858f3e536813a87f11e258225b3602fe72f01006cc4f0b42f31c19480752e7c5d03f454118026c99e1281378bd884073ea6e7c01a18841b8000c4f1542d69e60d011124ab65031b7d238001c44e0fc2e7d42d0a081e28297003446fa0023f2a629caf007359600231300502288581684d8c392e825cd4d632369ef307e03ed6c429820628b860232510e8229467b56204c63706f027287e2a80d089edfe03aef0a35006f6137804b737ea4c112d731d812387ab4802228309a810fc1d4601294e5ae21466f36041a5c77907820b33219404c87ceba091a4fde1037e7407f804927ac9c0b45fd87a196484c5304c339c34026296349011b907b8e098e6a8b0041c50efd00b1c324080b15385ce03bf0713d02f62778a061d91895c326d27068151901cc901c484c838a6a0e33a80179ffbc4044848f4200308840202292d52b010f53e3860918551d103e522750851840457c12d0b52aa01390916b1c794c89a026b8b32f0019a1f8a222550855d04c43125b020f1b69448ff59d12a059afa4f80a5e53b75017aa52b68018c3beb804590682504d51b6008573be7120272214848241e8a71a03f94a5188201b1e4003310bd01009882ad22000e8686701bca2ba9402609aea40978590f3144f5786e0056057d60115c7b44819341adb5038a70a7880fb074d102b1df687204a47171f04ce1d60d81b8029b80133867070192c7494403b1682bc0960289b340f51a986404acd1e7a033d14f7882212c43600c59e313a08d441df8021f81e4e0052364a5013147e0a4197e0050302f67986d00e93ac8900615de43607ea73259029d30b88021596c8dc0f998929a06dce541804744c84081f43332102fc8c14d409762a8f013d605f4b84cf8b9d08228e06ad414a64f32403b2606e305793ce0f82dd4fed46289e8a1a20cc30da15054a37288c2be455e00048d0002903ec26b3b00399a0cec2564c966c117b09840095883c3b046fc1e36c0941b1c981976228af045d4e66c859b0c7b981044694b2097e0e41000c55597a81b138837010f95b10800af088a103996c66a012fbf60901210baaf808ea8bce9014d818950599ba136c0d69973c819780085f0cbb13e040d11c010f02efc2cd3805d4f1c780055257a080a73b7848322c853060245068a709987eab601c3b5253c1055750fc0354c76a5027a7d61701c9b691c00a8936d980530e5dd4015a7790205f4b1434800d9ddc2a07f0abda601e570d1b04b03f65c00eb5a61821716db04c023a5835f81eb32d0d800d8f9e4a08e4479b101e87fe6b00f737990005d5b3cd2025cfa5a000f3131a0118c3ad1184e414448416d80d2c602857c612009cad0b5c12a8291dc11110685200c42e39a05c9872ab806d9255fc19366049703f90793101a096ab20106928b7605fc3d2ec0a686db0f865788a04c115863bca09126091f049f2ac3a05c717aa600611a9ce0141462316086f4838581f90479803124b4ba80458f9cd803685e6fb060caba31c0e719f1dc0812b0d0513604713d02380ae67431950d1a415d29a2a2030069ced01b6b276840135e63a2115ecc69203732e15080ccbff1b40a281061008c8395ae00428126080ed30aa48128020924037a91ef101c40639301a733b66c0961ee06612b4fd119032114f6a024895c01c0c5163ca40798bd1350c5246e69883cc023642f158c808381eaec98
private def patch31 := 0xd121fc3c0b0a74ca0036a87efd02b525701407240efb602bb3651d037479d4e81c3c5a5f425996a736111a74fd3059a1e01585e84502dcce881df000920f283f0310575b2855c07fef0070c3afb2090e826df056d168e100d4cca550043a7112c181909503020260dbd80cfcda2681648799c41b322488b010b5bfcc0012ce515c154c14c0e29a000ec7095c976d8028f30326012f5ca84e08e0f843e04637d4490e5f35c63c16547285619d8b29f900754d9db02a0aa834c0c022245e07d30599a0312465c106c61521d80ace27488064c19fa004d36e8168449c938a40d6d34ebe0b2030cba0b557f934020cbc68080ca9ade1a0a12b698c05853141c82429cab901489780da08eeee949015830be705ae264d7415a8c1ada178f118c9094b9aa5b01b9c4968c15391da9003e73248b00089ac78857bc6774405b24ebe004c12e47e09629a83c019ac84254080053f9400d5299e904af44550026eb3d4f034498090e0a861260c04d05890e02a227242c548d63a2008c2a92b50d02638488a27248b9c52018c48c18d8f21070d6d2a6ad8640810be8160ca48460a5e4f61d0b868be638201bc980c0718ff76a0aac8b8fb030791277817780ee900badae62c06031b59f04e751b0a885d4c94c0294a572120a98970bf013a8e52482513516d81594972f8028b066c50a8594e6f8297a5e5f00f71695ea07351153614d65850002013c77ec037a3c47e08ccae69a046c4ef5a055d4964200062690800850ff4ae056226cba818748332013e50c45a0804e7e33017b9922181d5303bd0135d35c701864fdc2e0121972b0815849c2982cb5d9d66036f1a63b046d748b0826db383bc14d53c20a09b86ce760256952750065954f24145c42c82083e44b28056a2b48b024937e540130973bde0a480d22800f19848705f741e1f801b2660ba04172d88004227f646045ecbb52c55f81a05e0afc0401002ef91227861f3e60b44c95d6d680ae8008fd054d46234821e135c400c19f2d0e045c38bb6013098074042ac708e855151a9ac174a31f5f152d46abb0075b42d5846b882f7e0912e252401258156200d1b44d2c040a53b260860f94d41133986180237ba54440838c775a172b11c0c02507b166013f39abd41101ee0a005eb204490a6d8971381534950ec0d3da4dce0acc60c80057101a6b822dbc403c134453d2011b5304ad0d215424004264698f42c3a35a4a163c81f6a027a7d755054c246df010f9075c80812ef5cf054a350ab004b4c12540bfa1840c00852dd27027c91c9102901d07400bda3d92014711f9b001f895c0f027998a90814d470bb20ada304a40cec6101602153b963805d602d6e143edcf190099950b60e828dd8e0102d86d280a16ae0d3002f8ed09028f0398300325ad67e1aaa7082a02be90a48816ec59674451e4d3180594b4343056522248822a3b4378003e5031008eee683514e04a701009349568c093a4d12200672e4ac04407963501ac12ada42f98ede3619beb955005661166009cc43705425e88df6c0ad406836020a6b7928040ca35c028324a28612cb25d8703b82c1a00282ac50ac3510e4a2613f9275030224916af00b60d8ee0023513f400aa63554904fd5748602af80840414bd2492e01fb2d47b04936aaa48064251e58222257a0e08bee691503c880c9d858db8bae412f960bb80896ee0ab04f75a85482a40af5c809fe40a383474b435814a43ff3b01febf516c1295ac88a00b916e36030d8cc3800b4c7d73c3455458d8081cfa03915222c4e3809f442958157c74826181cf8cba04ca20f3a0010b08d702af61ebd000544dfb505115222e81b34314e42ab050720059915d8605561c87408aca06e680771ef57a0a8e6a0b501d8537b800d5b25d0413099383e097cbc57c005295671009d3f2ae40a963f08c14c523007043076895065bb350d812919d23004b41439c043477a650067baabec01ee5519e0936ca96b05591622a80abba8bd412b032d240a8e6543905570a84c8544c368047215b49040964bd17e013d9348e0000ca820c0005b6e3e07ace521004157a210858aacec6005e86df520948b31d300d3275d5014b264d680d754a62422c527c24180494849822a08db600b6952e6c010312e3014d742cfd0a9c1b4244343c2fbc808f6326b3039e81a7a01f53a6710148861b4e13832504e0c2477a128889976e840a153c6a80a4468d5702cd80f1002a681a0080d861695e01652801202eb890a20802c9c3400d161a1c40a3c854a405263f80e046d920e940e15dd4241a765e05e08535c5ab84f5ae3d1010add51980802f11090c3b11f708001bdaaf407089ff2e03e921c8e04db55c8a001bc09a1c011cbf73c0a8e0e01b01fc8f88902989aa0641488e59f60a861e4ac03f0728e280fb475508631a10cc0089c9fe6e04b352ae205ce3ea5c434411887001ecff68b0d420f015811a29cd34312db8a5c0a800188a047705553826f9f6748251a4028e0a5c63489038554374867d24d42c14946dac003e7125db02d3834ea813140b8c812dcc2c82097cae95902fe7d10d023136b09c2e2e002141a4272c7c13ee50b598a6e1b57b42b7627824056b16454009814dcf819d3869c41490d707a0303135e301e76eb74865920a84805a8c271c09e01d5f40a428ca8c82053ac3a84dfe0514a0a6a214af02898c216827525549820b631b760a1a81ca0153501256083bba6b5c34b04d2040a46654090c6c6a22c8e5b2e70b00e4596d060a56494a408377915b062436f34c54bc8504a094eb613c020a1f7c28294084434040a439060964b9c7c0bc17be4101e4bdb14009ae24ac608a4d8cbc050e1eabd0040c7b4c00795ca58e000f2242704c223f13829590d05009ec8a6e20786dedf80b5582c2c82132e68c00ec1a349a05770a983043a06762018e42c06813a92f8f406b7024f30a1f4f7a4820e36d5c8075e379b0277c2370f04aa41d00067c0bd6e00cf8f0650095ab8c4012278ce410a7b0916fc0a7a21a3c03991d016014889ee00662a7f51c14a8308f007ecda5c104007542581e0bcd3cc146006a7c00f4eaec403667e4a301e0bd60a00c0dbd50209e66b5750bfc75438807ac7e218023240854199c8f576030a3819d04994516c80392253a019f684c0900dc8d0b0067d0d86741159a696e0784e1dcc05220e65b82313430cc02c23e8ac03f31a02310985cf9a80c3c664a04ee1ea0aa015b19169033440f8e1267289180333032c0e022a6bb7c0cbf360f5868a0d842c209a3d8ee07d2e90fd00197635a861ab6e120091c556e4058ef72160ae537f9f827f02d614118d9d05400951e0a8051727c060229b374600d3de4b8e295eab4fe00d66d37500c5340be803fe1540e0844dc8e701975899982392c56b807fddc50e0714f9c0d050c2088402889412140c65c948c123b0adfb04c451c00804daeacb034547115a18aaca52000e886ef00087995de400de3a85208904e69401cc884c58225a4d91427050e6b409ea4916a08777df3200742bacec12cd302d0144e58b6703615516582771855500f9cdd59219f4668f2039d7aa3b820f3644400f7dd4846098405dff0cd30c4ed88f440b82401322eaa000b6fa66701865fd8a001b4683fc2f45d810819ba82d0b0bbd7667f814c42b4c0117d7d2c20868d40e6099a8c256817abe570c2e29ee8440940b1436013a8d23c0a7f96f34011994cbb4165a18f3308938d64c8000c6d11c0a4d226561938b183000698d06602858c52c40eb9de9a229bc8747f03c3696fc055323cca012793aae203c90c997226e8766989542f7b8409550be8011851791c09e05898f11ea36f66c3434490c4356a7f33104e83229b003fb49bbc0d75ac48809da3216f0bb377a1001f2808b6c054e2ba30221b0f5a6049351ab286432bf4c811996730601dace6f401598b475828210e22811818c81809ee6580204fb0549580e145713c1384e0a2a09ea62ca0084687cd302828a52dc11159c07a00c46df6c0462580cd80c7c533e006ea23272092cafc5604cb0d2e600cf43564402ba3097e0866d2463034323b8e88bb4543d4339c71ad4174aefc3704513512f85a092fc700680a7ed407542cef400268c815012fc382ac00ea0344202eb148f6042868c738088bcb9c009898fda4098493c1f09fd8903c0612b473306c1d36de004cc2ab550c300df4a815cc1d25c085d5462a07e6dec7804d808ec8067f0c113807be162dc09de5e83104b923ae602611ef51c13c8b000603b50fd09028b0b5a6825f23f2600451ae59a0015158db005c77d3c81121dcd1010a5a08e8066833f1c04f90a252827d0b20440a99e43fe019b154bb04dd268a10141a38c7c136c152e4157cde65e0405567100588848ca00a3ccae7209688d0fe01c288e2f81c0ba75400041de4ec09f20e80218f03d7ab027615219031218b896059076f2004d13c658062431601053b8721a204c70a88c089371f5081060c9d680b008ae6c0940131f80256029a8024b23e5a40cb1bf41a02950a98e00b8854d080c1c2a5ec016a29862012d1448d028c832640240a3a688293e0fa22118f0d96704a6074f185aa3ca38c0922158a402589b33100928030006778a70c41140324be109d14032044c596b3020cb323c00fb8a854c06beef8fe00206e1590097a2acfc48ea111e203370a95310741cbb381a4bb95242a31cc472040a8473101d086a63061d9cf90400290669008d24e62904d234c2b80bb440240116d3d34809d203c7001018885c86710c930c13a426858089488e05047a1a70c840944918802e6033c407dad709e0043892018109c2a26c134c8a222022eb570402652cb9b82310538ec1278dab22216d1183a0c205cec200d5c3815c0941e53f609ca01035085b810eb024328807c0bb82b64003085cb4f1cc02b89f8158c0414411602bc840588fd8e604c62969301d13930dc12e87aaec164e36f090a806a73c8123a05c8402f61d1de03c30b4370471318fb01bda61a70531cd308e044504d27026d8262000a5c3829c2ebc53d9409842bd5702e60218f00c3338af43108114a81484567370c88398d18da48d5be028b93061405cc6cf0604a2122db0211b083902c71e897a039f0a48b00d4019ae016f3ec1b80935f0b6206fedc97e044d5b022025216e5e8117d581800494fc57e082d8761784cebb58e002921c8e409845fc9f01e61aba381f5b05644114d42ac800210e43c028f77ce601d73017cc0ffca9cf00758392be007c071ac026105749c0fa18c2c809a02188d019f39b9a8214ada4cc0e29c594a05b2f68ff036b66cf9008942d2f845e4a468c1878a9960008d80ad6018cb2990451cd4000409764790e04a63ba5e00c6b35abc0fe048d0c10290c86801318487a822c91b84052ace20d4049cd5e6804bf2544f8520826ccc2ead75bf2059c802ee02ec7aa2005ec20f9700f61a20d218f2849470b7b70471015b0c0c5811f11f1a213168032404285ce290208b041282af9c33e209560f94c01f05756e802babdbd032f08f860289ea80b20b6f71e1880b6302b1c0709bfcae03dae662d02537fa3681f32d06e011a53417e044afad60013e7baee82231e877024620d1fc093c6f4c503a36d20b8a598d2400067a0a98204d0f952c0a1424b9681a4b91454106d7495e0006f260c02b3792a188240f6d1c2b81e78d20710db0f603fc59cc105b236e5500ac9d733057da77a4a0c022d32908241b4cd04f71970d4020006b450caf0b881020520b8502ad9ed0180568f648213a162cd381e2b420e012a8779ea1440fc11b00fa7bee500642ebb480ba9a941206f4dd4b0126a7d06404a74142b412dc22802042cfe8c200b18345582571181c8320c3533c088a9a53d04903886100d03f555820e5af500045c5231d00518381701123c56a8126891246092a6f00e02e278055825807e23830e95404e05d4c86380bd00a74281c03633a812c4248d202cef11e3142c2091004fabfe10011bcaab32070cb2a11006c76d070227a3e4f800a20b84000330586802eb7740c825705d02840a4d2658094a4884e048e3740288d5a29c102a05115c2081c5f629030f70eac019c266a0c3204f3804183c909b002c869508804e835cec10655225a0790b35ae03b76700601413976ec05686366215c6eb0e801298027a00c73ff2a0200a029f206541ded5049e0b26781db9539e00e645253408909a83513245333500eba87b600855a34a400ea5232c046e38a8a818b031b680a25e498201fc11332041543ce209c02a087c2635bec5c17b88361b0b207185882491322083250551b81806736060c971166205b7b6003410ccf4b4e004eabed8
private def patch35 := 0x123de59a806f88ab6d0b7b8ea8382cf055298032e7316c0968ea81b0a279a22201fda7ac8023e64cc561afe5d54b0b3e6918d811c10ff3036589410a0884c06b20577106d282cd08827c244664b1604dd2a186014d305ea819d238de803761659e182d0a04509906bbaf81af4794381398f050e08a20cf2b00a09c82f057c40da34134da72e40290cb77805931386f8a812f16442e6a0a426124f1c66a058634c2582b5a2f234088a3ac6a1504e1b25017b9a08f8237be016430693b60a0a8260dff0345385c281784189e80c7cc5f2a0aec7bc5b000f4b1dc01c387ce0815ece90481b223a40f059201e4f01044b061016142826809c8aea0d00019072382811a9988163c7110409c4bf5c410b31d1ed00914958500409d0e6e266b214b2057827e9f01ff3d58000829cb6500a6cac8bf059007c008031a15f000df096ef809b4c898e00e092b09018648e33841ae6a1f003ba70bbd080a725a0064c2aa9ec16246f92e19f6c61010b397d14286742d276003666b83602fcc0f7a02fb9168286bf0a1484038a42460012d299dc08009ae30043f84ef5c03164b40c0b045040b1c0c579728295abd2c0151d3797a020d34c620b638dc3e014a4aa1b00cb97a66806991dc1005781ca9500b84af65815c419ac604c0267ba0af98810c0632ba166c097e51a8a0790cbece04f93af2585ccbf886c161820044035d042c203f3838790510cba1a40df5fb46c08a2f78b0091d5dbc080be036f3414a13e2c202f5320a30242515c382bb18009c549d3fabc04e92a89f010278389820f2e1af84bf235b2207e308c0b016e98c6201fdb1cacc0085cfe5801cf20a1f0ced64a4d0294aa731c1145a5c6e037e40bc3025994e7981edb75a003504b2b94001f249f914bf6bc71024938948c0f948568c191ebc63905325066f02771359c014c878c04082e17730023095c658012c70904303ca8e5409624c2b504636c6fa8552c943e815e47c0800af62088c051148ce600e2ca0630344c20c8207ed05c6b01fd9588d851dcad208085a5988e0a149c5b5055e106be824534476015052d866058c88780057911230021c25cb640966538c6048b2a87000c99769606ad1ef0cc74c00bc0618bcd62010d5a29ea985ce114d780052638540276c536603e1804b48220a3cb68056a14d3412613049500b8209e300364c600815a8b68b60a6e9ac540568304028020281e6015c8788b808170082f03437df26824ba9c96c13102e5401ae82c80a01fb24fda024d3830800d2d19ea81200d874103e62259d82a5a0c2d415c40595e0888f5025035719fba00fd4aa35407465981801713006c052945eb38186c6055c0d86271f0198868a7c008d9766e0415cc011800ae115440ac45e42204177e42a8232216afc291526f0826550620c0d6620a66811eca2064086cc674a18c0d15ff022e481c4806d40aae400661bd060a0e64e14022614bd705f53d46f012b58138a27b6ff952022929fd386088a5c8424325920405051f95c02e98012b8144226df8159c7a880092a08ac10392836bc00614ba0f40e6e07324069700a0f0c876beb300b2bb3bf004d87877402852d078038a8706082313924f84a29cf5bc02340e3bd0012952a382a31a04bc331d9598000a2c935604097e04a817e4357780025cae300a449d870055433a230a80aa24b00c9d15ea800e66ffad033f8ae3a0095caa42027a60ccfe0ac419cae02ae8bad00144c872fc25cdde5dc0aac5b09004ee2891f042e931edc15805614804b24df9b02a38710402a99602e4063a541402a7e6f90f13ca81a688267300464113967cd400ad142440b9580aca04cb88aec412c5a10940a1ca18d90cbd5fab501f23f440429d02df3204d6e8ed5139b631610079b81c6015247127a16ec70b4400bd625a9807fc4095000a14fef8117d2b09901408d2fd018fb50b5c0d6debc5a08ace8c031d2c41877817bc6518015449e11a00b0e4f0c0b027474e802bb01d6012c475d0e0242f6ecb0cdb452fd0533485234153853a0809faab03304e85ae370520a28de803314b6f4011508a7e086e2dbd581a0c3c47405be472c00898e984b209094c64829e83c5a8247a5306c0a965308d010f4ffbe84eb0a8e940ee168da008a8ded5804fa5541a854f46c4644360a4f540a4a76d3c0d4232e12823182eb404b80776f40355185e504f554a6402a0146418152892944215f241640cb8608918564c6a0bc083a3ea8c00392946c0bbb77af104acc8e510353c3a91605aef028501e2195cf82829307a41444c9b56019232fac09aa86d1c863cb6a1ac1500ad1600866e811105181d6df01f4a4cb7c20edbe61c032706e65146757d1b814b4701d003ba432e2061cf963005383441281adbdb8141085a5c0609ceaec55105e93e4180d149323810a5594fe006f27c5d045e5c90f02a094313c0bfe251f037baf514404fa1870000f948a08811adb80f8128f2604100d51c9d305ad424410038a4725a02def42bb006b918a280c9c6a6b814ecb381a05dea5b2c2af28967b85fc3767c82e5db3ccc1a5c6b8a3041477c2f023cb5c1a41470bf2cc01a48a3850435700ae069a0694e008fa37a34032723c2d0c9b65c0e009ac903500a56311d409cea9c1d00aa6c38a00d0c4481813847dc360a3280cac033f8508801cb3eb5cc08ec1bf1a050a8bf5c053814a7c068088977c0aa4916ea0a821ac0b01539049980953f9a280e1dc8c700a7e2585e0d233a235008ec9201c11ec4754006c1068f001a190e5601a74006640d7e032cc1634e1e870527358348510c3080031401cd8801a124825044e6f05f00cdc8335067724089609a27c9e703190efad843cc8e3240246459de08a6ac6380c293cb5c8146b7cb0433f52513e286ebc226006b8d8d0806a48642406fa41026080c8b6be03d94bf658115c73150013a478b201d52344700e60f7ce01bcc0734c140074b74096254e430ada5ed7d00094497ec28723903606ef0304508a790a7600410c8e6807de3622201f51f522050e1bac3028c9c2024018a2aba8056601f6d047e5d8cc00dbc5f5f429f4ef6be006d1999c045e5171a01ec30c98c0c2859eac08c47467f02f265d66864e13396c14a4039de15e30a54704f5032e802978a30140c36181620a600783504172316c025aadc11400b62a39c0a5e14007013b90401804521dddc6d34e0654022d20879004b9046585e7bc640014ac0c9501898d88c40a018dc3a00f84710a00ee099616084eb3e3d00139064a80bda83d540bea1a8060882c4dcc207170373027923d01400863927e077cf5887052909e2f8df63b806c32b16f0641714fd40e037930f8d80c44770380d9c106620385105bf051a1d081024a2f637c29a9d2d1c09d06b99104153ad5a0158c0a7400c7a0ba0a042b1395a0c9a59e9b81e9245b041188a351003844637f0b23794fc8228b530ec0eede801e05d70c01c09cb5719a8448bc7a780c0987d90076e60af7052008419868f891124137431bb80730f353a051b0445e01e918eb900bb9ffb4212211d0730ced05ed7056cc283f40f19c9324003f1bcfd09fa7813f8163b35b00117d9915a0448c5efa0ca15aa0c824f2c04342f69d90e419969d497006c7cd39004fc7229408462d82e018e88f6504eb118d2819301cce82092390da07b4de5940d0b1368301354295e406b00a6f818fc76a302a804499d84db974dc0074170e34335111183016f894bf027a0365ec2851a9da202f47d76312948781c02850664000c5431e78050cfd5ee0cd74821880c246322013d4e60840716f5cad04a72670a063a28574042a6360b4099c55db903e672473828706b2280a9defbfa02ab170f5050a1c22e828292e0e0059e17384096477db80b367fc0b84714661a81074895563468a3b2304815c6578d36a9ac504d39d43b0198a974310af921f9c0a510ae87003e08a6f00788eb07e0cfa2e03e821cb373ec42562e218022f04a0902cd8249381b9b409144dddd9afc0a0c3483700d98be6581eab7d560140c6613a09549a529006172757866a15761011504bcf01834d1134028e800d4816cbd5760240431ef014c30e06b0d001884a8100c490001240b942216c2cfa4b14b2448ae82808a415812e92f84c09c86290300eb8a0918189b8b894231225a8a05ad04ca3050005a2108401cad8832d1338a207a6a9a6403404057b8001330bc013e43f99608cc8b2000cf025a65861fab474033051d0b2032674f5503d55992106280379c01075a68b013e0a471d001a8a869027c0861f823462b8300334aab1d08e88aa4280a8b1bbbc33d45e92211b9148c20bfa6d43a017d887cb421bcac6d206eaa9e9c04de36a1300aec4e22033d45909c0842b2ddb02a1836398e7a0c1164019dc055a0200fa23000d947fa186369e881012311a31e09b2670c1041d0054a8046055db810d0ca4c80634946e400f71fdb402380e38d889a20a25e2812d482d03ed0255b824f267314085a0f2a011123eb6901f978f19820b33f2b007f1d64ac04ed01d5b0a1e86240845cbdf8e01350c21de002713c4d0112439a20a7689212402960db780926a08720206826be0042c1a6f80a76069b01776da1620cd02a49004a936baa4133cd3148050af01fc00e18847080ab44306c13748919617d48da6904243e925025722f12811a4d7c0e1898bb0bb0b8363f1000fc1dcce4022df045224130b45203a16c4ca055304ecd40856150e005d87430802324fd8381d837e4040289e8c7605a2fec17040d65879820fa9c78c0b01fc9b409c41dc280ce20de1682621bb1e8103100ca8185e965fd037c7542e861299a9640059e348e0838c58f10aac7fe5e025a89c63409a9ecb8202347674501bc2ada500a3343af012dc2830e00bd0f0d004d108488824d2490d013549803202110e8a800138802286668b54500965efb66076a88a8a04934a03d81b43ad2282fbd8233408d293d7f22987a4d0008dc3627012aced1ec0872ac972037074e1204f6bb98880d012fd6805d8f907a02d773eee85363ac81c12d803ade0548ff036039d70c3e05803b36000e2954cc209a03c47a02522559900fb2a1bd80e60b5d7c00bd0d4a60baa2415d80b3429358018dd949a081c55e690abb7e21488bc18cd040a9dfb83a0150fa9f012438146804044244cc10894d36205c0e5dd4044c56a7702619521280ca846df619606e4a404720fcfd865088d65403961811204a502467091c818c180dbc005f426561097e070c8729a023381c090087347aa449f1fe80c095c6d88b097a84659059e3ab3b00b4de4a90099426034049343e2680a23f46e40f0da99a8066cedc1704a2198be06529db1b803aa141961592ecd980b996f047861d9358bc2ea1b68c8077e63a92026d7f825016a3dd15012783bb0a01830ac23021b8181a8097bc385005d9515ea344cf55a904c31060a81e0ac07fc1290e1000182ea999002d66e6fd810640040823721193e080605e6d01b182659824098b60c2ab9f090a06f2dbd23085f83e7000a63f6644084595d1e177e5d68c04b92061609f63133d4236210838131f038ec02327fc21825a0da2b40355ec3c0095257099047842082022f98271c48a02765613630405601d27a8dc01b3a6b9d41288ba9740766d308d03871255c80d5bf75342644ffe30049cfc87102227e27f82561082b810a485c58049263312010e7012c8a5a84b09809a9d6b760598c5a550cb109c548025c192a01014c5c781880a785609cd3718e0164bcc0ac10696c0c203dafd90402715975381cbb3f4f40c51aabac096216c2f0442480b705f4b110701018664a02506ecd8c00618266380e740318409954858a2692dc9410484038c30606a776a00df9b58aa20287832300f37650684aebd07180ba48bdde1602eacbe0c0556aae84aa3cb74450fcf03780284fd1580cac04422025584713411f0fb0ea0572f1c9b0c8b3743780e73609542f692fc0600e3038ca02a27926e02348806ec12a83681e094e2c87d0be15fa7e86409ac3f001181367600c4fad880c015ce2c0967bbe15c0c95c323805f2e593604434d8708440064ce40981c6bc40936448b90443338e3822724f3a8127c89054018103095095269f3880a83868d8207dea38014c6e35dc0031816538020300ad005b1eab3800c90050c045b054e4054d3bd4380e98a9d0415deeac460ca11120b825009d00810ccdf390092a224f008890519a024914d01424160282a116e66321046f3d64a80ccbef3ec0559d5bde00e4ae6d3
private def patch39 := 0x7390478608e4ef596017891521823abc959c05027305609d4566a603c988aaa0231156c7003225fb9413b731d6204697d0788037ce823004e600df60b205c0ba008979596066aa36a1c0dc59f61c0894f9d7708b36f7ae0d4cbeeb5c12dc1f5c819da5da9b02ec82f460085a81ed02e401970e0437291cd04161b1a601044aa6fc0a983cf7e038322a2c007e8756102cc01b3202bfe510b21b0a6fc410a8c97a0e816ec9d4d4107d895800a20be94c01902b3ea05463a5c441654241b20afe76c500cb46aadf8218353a0033e029532045931ccc14207b6ed021d251c000c664c07e0b301ac4801ba9ac32819e879e6c3285a9bca09aa6a6a30ce9596fe91264bd3f80d0e1ec1602ba397d90cb0706a6016f49a48c04b66c9a609dcd3c200b2588f05054db70ca836445795a02173744c055b44e9801411a7ec4150546a22111b37c092d841c6948249bba1084f8a1d19c125d2cdbf05732e2aa023e8e4c08023a6aa24071b1455c0d832ec5481710ffea47251704c600c45f3d2052e4eac58a01285c20532dba09205527e79c058d0a8488063229eec2b863c35013dd10287008d107ec02250afc7c12d1be20403a10ee92058a0844c84babf1bb810e9c6c302aac3c5c904e36941a86b0a0f2f40fe9c84b4134b1b64602ac904d2017e48b3b854b0de3f620151ce51121b8ad2982bf85a41c360c721283551288ae08b526de7808808bf4815e46a2340a769a52104ee570ea02852ff02c75b42f2d41872fc0c201aa2b7e182a12623ac08da224c40a7c6d5c202ab4e9bd86b31df26400b0677a2075d1203f032a8f6558a3f3b61400de57b6200357308ae0d5f1ecc48250b357500b3641ab00790eda4b0c926510100454cf04c0c4a3f99a072c0176d015631be085f9032d1804089df9215bef42b504d24d71d0407c7290821bd0b76817171501c09a683f549288a237b01339a499a048d1961102027438700b7c688fc268e1fcf8389862afe08d198a7000394ab6740d19bc5a409d05de6a029b93a2b81fb101cec015a6502e051d215770c8e72e458249872b5809c612cda1aa013daf0cab17b5f00bb4c10300d4de250202c0f76ec04d54132b825f8eca9831e0cfdaa1109304f405711ea6282163ee0e812f12f4a4254f151fa0d28530340141c6876c12a5ba0c20065308cb01aa8a72780dbc9a6480c1e3429e012b3106302b39222281cac440fc0495e25fe08f8cedee0133875410a4c1a3ac814e0d1b500730ae30e089410be38950a50de01524c62dc0a6c968a10afd8aecc89bb1a5d6c13c97b98a0a149f98003ec8203b003ccc100c14790d3462a726b190051d2110482af8014f4123cd5562087cda20303eb7d2c08163bacb1809724920e0866f644904d66404c025b3520f814a50c2ce03cf1f5c70d0450eb801d342e2f40fe5b7c9010852b93705474020e829793d71c246e3344e03840ebb600457db6a00279f9ea40c66272e8012ed773b00869740c81ca9aed180bc9e1d340504d5f110c226932082b38ac118052255226047a457a405651125182b308f1e00b0e3a236055a3e39300be96e1b00c6caa34813bd5ea9803f728c50018983f4402b3005110008dba6560ac82d83e046074a4e02ae0803f00342569f81a389fc2810c67a9710042ca949c21b20057017d30009403e226f9500c3269e1c1119a8bf80530a535a04af5a4f001d1c194a408e6124ae1a907302102f6215bf85ea3b280013a95a2b8027f2b82c0c8f6dc3c0536254dc432dd999840a926e41c00a58832e052d4883d410b1a643e07a860f260d095384902a31b825c0e29805b6180cf989a03b31e99f82a71383d00c71c156a04110aa53054b0d4a2020dbd8054130d0f46811ed298f90423159830473c668300dc142634185c14eff0341828e680594a63e40ec200aac08b4ded6202900e7c90a6231d0e4627651a28096eb25c102783b9c005929b9d783020c5e080a0e0ce1003ae8323e9075af2d7432d97baf406e6fa1f711f2926760151064e382bf62f190061514d12128f894e78196c2b660150ca8a280a7a475540c863cd4682093d621c00922d44005a71ac90022f8bae582111dcb8809d87b720065506dc304fa2050a814a08ce344e6a09a1a2918d5cd6151c23ce080f6c45864029643b3005b519c82032c463a10040c9456804724da1c06380536e0c6a6ea7c803345985c03ed3d6f8019afe6a703a77e8b980914a209c34b0f699a19b282200011e517bb000a2a5dc86fb5964d2029507e6f0ab65499f84a714ae9001d63db700a9a164c30d13034ef059f32ab5815386c82807fcf689b0a8a5f393810cc7c4d812340ed4a2038b8b5c02ac8dc3d00034886044c82258fa06e0f06240b44175ae009f49d09c027116716080ce919001417f94b01feaf99ec13753c318033a7ab8c0075033d601cbb1daac14a8f785819baa4d61053531a6a8a40b5c178551096026164a9cf2a04d5013238426496440052d6f6a8096c676510d0a3b8c205aac204e8121ceccf21a920cc0d01ac423c1004bc9d02c218c3875202e3244cc0bf2710ef855bb42bb406124910a1084c3344021f8f86f01f53de0c001464824005a708dd004651e75c014c4158502229bae1405acd46d70b2d8765082133ad174039e4b8e009889c1be05411b01b81ca3928c40f59f2934019af96a900a99300584994941000f39bd42e08c6dc41504e01dd0f029a96918c02ed8ee6e1a580095602c288cac81dc38a85c2f3953d7e23fb1997b03015239181a5c2d0b00e35f6ae802a3145ef04736b406069b9022e8091dded3e0776ef5ab04f05080d047dc920cc0f9930590026b00e78005091a77006bc7461c14e84d13c19e88117d1cbc48cf0823c2758d014c09c18c10472488b0beb7a03d0013c930400736213e010eeacf5c03ce7a6901448c696c0117cad54e05a31151d0199543ab869d0851684216469980042b235400d9303c9814bc5a35c0b8d6ce121a044b9b2000a70f7901e43df328045e3533200a852b98037970b2282533090b01195a1a70065d0acc60c7c4692480d94810e00d960b1040400e32d00273301b801c2b29a3c0cca1586806e0f29d90ce24fa6582078d2b980f7c38e0a04e8f8e54049d608618168bad9c412189acf20a402693709b18132706689a07c412957a97203ff1755b003387b0600274890b40fa9e1826061ebaae90518088ae025996f8c011645a55406c30443b08288810082960cc1c8037e3e9fe0a4411d19001e87d02021fb6841c12dcec40a19a88a98d12566e3648270a6d304004a3f9da39c48a95401ef8e03c00abc0197410cd9eb46090ab19aa05073de38023134b18414090282c3324e82c003e9449618045c7d36c0cde0e8361860d0d970c931df3100944763ec20f61444c15b0bdaee135f8161d022535f2bc14907f0421a501c811046949b1c81a74111440339bd5ce09280b26413d62c3788236032a3c30859ab8c174ae79c803a27c44905c8310a102fa5d910a0a1a668ad051d0b273800d13ce2806f2351a01a440849a0bc66811501d73d531c33b0e9ab00824dd1440c1b6c2b309eeb766e4015a3e02c0a4400c41010617dc58250aca42c13cd0c01a0a1437d43126a7df12015f43d02c0d155d5b209be211d90c560ad4d822135f02811049454806cefc5050382788c601c93499200e6120dbc031b0e9ca00098de8406462fc018090406ee212631c875045867858052d41d704132ca4bc8069d0144303707230201689e8ce4291a298d409a8119e604e540c8500d5213d7c40515ce7e09da075a5050233655028b0e5074273204c3608caca82300956698282859113942c660b01e33246f76c025413db480094634d40f7d9ebee034469b6d04ba52c368433c6646c31ed7b1f20404cdae72c0314967000a213d9832c01043803840ef7904236b48585fa2be9501364f3294277cd3601036765338825aa2e61807b62c846094279de812696bf5900fdc454f032b509b62002f12994003626bbe81181c1d580f94bed9a1572f91ec00b784ef8025ea752c40aee168581290ac33304f8248938656a734c41434558300a0a1a4f703887a65c0206340630104dab274050ad42b000c9870de00d41fad640fadaeb1e03e114c400bd313f71028583d0cc132d248c807dcd6d8614f434413021f05ea50045ca0ee8124d1846e03206ef2101cc8e9bf00ce1fc89c09269799402b9283a182382ef34813011a22409f63b0e6029d73b2a019f3f3140102db5920006b1117f04ff1dc460045c1d7bc01fa3089a0696bee9004fe2140d01c3bc13d00bbd1ce12082c6569411402fdb405a0ab2af401114be6c02ead22d901fc8846a8614aeb6f4280decc6007bce04f504e23922c02781502e0054c156e214ab0c0d70a5c7b107864822f6ac0e749cdd6296c311da03ab60b1e116c1a6ca00f0dc622c085282a5b042d5e4cf0228b1119c0c39fd940088ac68ba04d210cc681bc134be40e28e7db602f82a36a08ba89a85054cc12484139c9c1e2099483c4c04214232d809f3b89c433104735c29a474ccf0cb234acd815b40e3d40635ecc76185c06e8b0a504ed8a012cbe878410f99083a05470213c04c02d4c481833c968c33c46e12419e022cc712fe7aac2822d2f62042bfd8952605bafe11f020a82ec1822627178820a2298222598e861504693eafe8108bb192c30517db4005fcc3692017a88c0e148f4037c413906c1d0090e2761302898304f809a39ea0410240c53e04d7074bf02de7fa56001519bd6c11b96098208223229410425459086699a71f006418edb806a4f0cfa0c6a57a7680c34383fc62ed3a65c0454e4264048427b0002209ca8ec30419b1cc0992718a8036d5cb3480a2c3d3b412e4e5a5009d2210420cc53ae50855540c0bc02897bdf211e4f961f00eb17bb1825904d6c00e2d48d0a020f110810cc10a4c0826f0bf358333ccc8ec000ac8ae000c35a1840c4c936d78cbf997cd202371048d005385caf05bb9e0b3031956308804b68571c003a313ab02509196f00a5e0602c04e267b2c012787078807034daf80ccde51ca02d85c75004bb1acbd0a590ae6680f2cbb5540854bd92d007387a6981d5b8a13406a0d2e8810531083b0ae57d65c80bb38a9ec11f85f40222dd03d9809347a911866d8a32086ddcd25a0047904cee0bac7044b0207b2a228664d845b0132b0bcb103ae6fc5a017dbd249831546a46c0680f100a0213595728225add03c12a855b3619042a1f301da840798195b5d81c036e1c90809ac31042043f452f8825f9444280cb8fc5b4069c896bf040c64446815e11fc7027c09de7e074881e960c7b242f3026906d2580d617ec8816c2506de00e98683481f507ba5c0f95a4816083ac14c4097574f2508ca42a0482174f867601b89af1c0a2382c1e81c71c5ac821e9eec1200deb6af3015a74b2704d6b9f9242ed9afa0a3640de5d3049c4243f81a13a34a4533465884098a3b4d400fe1d7a8056e299af010f8dec261734df88204a004ccb802543210c02f1fcb840844bf400020841f8c05a4a55a9812d830a76132508c46047c428a4021b26d6a807fc20e7a08de89960095e8406d825699f2e00e4998b7017dac7d0901be83827013b3f5334130c6c12a07a6d2471014284e05013b3dd58410350b444078cd150103f72f3348199a69a9031354ba12079ec617400e36495e82610d21e809a50f5fc14f4eb1db017e0c1a301603d64140ea422d6a11b075f34112075b1b0a461af5582ba077e0818ca9dca10b471997100c3b8197430093f3c2188e5da0404bb0d4620629a6051c0cf1a53c02764d5c8b043217f1a8416c232440f68b6cf0239ebe2bc0a9b7cc158a5e87b1401270e111a076e92e5002ad79a968132b6e8d0471da9cf434b0eb9d70a06760fb80d2c0d3948eb19f26c0394a8ae502fc75a9504972f0b344945fb03a13fb00ca402237d09f81b0b881f4124c6eace157cdfde2026a4b76f80e9b8a8d011992b8fc08ea8b89402e86a900818e37f5f00f7d3440e0584d7e0a02f877426862a16575c321cd0a4c091460132043f53a2982381b959804960a062172cbbdda0052786fd00ff9fdc1c0d05c90f00782cd495005b1c39e8654890330112940126006d06027044d4f44480a240e2880b15d4abe01ece86270a503af7f854625db3443b1ff28803930042702f413977824f0314340668b264c12ec7031d03755551985e11799c401cdfcab209242cd3500c9770fe01181b8c1811c10b062076ace02b0a107c88b01603c40902e1459d5400bcb1ed603f60432b8123979c24118cf328015a2c324804753d0668232a2a20c0ff40cc9e093c304c5046a0e8d7005b40a2ec50e542174170e9824b03b06702301a005db30276df325628cc804fd0bea502e10088c013b011292b99e1878405f304275306680753d06e4274d3ddb814faed55603a4628a809f012f954084c5863009322b499049401c7380b23cc6902a79e207209066700e
private def patch43 := 0x8d64df17c3674788020353368e0055b50e0602c708a51804564fc3a08745373404ec648c78261a00aac1654a387a07ed0dcf101d98595e8241b0b9b015acc3b36151adf32e09e59a8590212c1a34008da621fc04bd102830abb72b88811e279e7830894fdee05951065704597c49d8c4c48b90c0c6e4c0e00080bc39404aa7504884fdb08de409de5f80e02d730989038379d45023438a7e021623ecb6161e167a70d4f4f0798261b5f5cc157c23bbe08550547a030e910a406bb9994c808ee5f9f606710d622038f73958828731b1880d111bee4015f37c77007b93f060231be71ac145973a7209ceb99dc0535586528a9907a8e812a976c820372ffee4052b5b83505cb9fed7c20ee54bd802c701ee30cc36d09d02830829ec154cabba6030934ca0013397ec1823da3fb2c0cb9f8d0c08eaf409302c07837102979078bc1341ae22808c43c711081506bed80934968300da63895004a8003c2042d4a77e829695c88c061a28506050841bb70d6628ac580754d800c04de66226097ed7d4c04e66940f040f22dee80612651e20a8656dec0500433190261a4f9cc2a82550ce0428f76ec1d821fa6c01483dfb385101f422e098637ebb047b7609682259f7bec13c98ca42196ada93d04df69c050636a6daf006aa1754805b726828032687304023dbaf48c0002691780af4574ba050223f33009fbefbbc01de6621605a9132160d870162c0419abde540f1d13e6e064ce5ed4040381e89864ab7560c12ddafa8e06451f8d5031283324821fbef03c06a06cf9005a91dd9004ff39f1f860611bcd41608470580a90938cf14a071a5b8006c10b3c09a1616de0ab07d8fe052f53e3b810548875415511308e09a065288152d5364f021d3ea1bc0a9e4b9be07bc2ef4b057814e6b006dca46d81379959e40ad26a87804955a9230136ca42f8265598eb20aee4408901e6920df80cfa4fe7c2245ba680020b2c96d0a49351d385204ad1d00d9d0beae04032895f0beb806af022d3637f81508a1b800118b5b8301d028bdd06898c58e40939696ce02d8653ba03de8462380fc903ee433658d26e20c331c3c10b3661af09564069fc0a01726ac02e32fc44202698853823b3348180a4e2642608ded5ddf053d0b0ec009b3a6c5415c42b9920ae43a831007a9825e01b2214d4813f97788e07890a0bc0d2f4be7f01fd1c3c780d9d8bdee12c32e4c4056a25058889743aa000e898c5b204a5274db05642e440066a1e296414495e0fc0acc395000b4f361b302ad1ab2e04a614b6cc03b113e440b85866a300f94a837c0c96302320ab269cb1025580549828c0a1868053214d1c09f4b9c7810319688f006f4bb28c0409bce5a18b25b6e715484121b8075c7782c0d154be6803f1239820d6c1440e057d4760fc13a025ccc0782e8e4101278cf13813a483540050241bbc03b65dfab03f178ee4804f122ef41580ae0c80a907f83d0d691ae0806b48d30c00fc5ddbc206cd041db013396e25868f1c970c0b06401880a768bc4b01eb6b994827f8008fc1139ce2d009feb48220553360368aac19009801c0c176a167cbe30b04155416080a54b22380ac9f8cfa007b24dad0aa74ddb28ab30521f042e65a170084caaead007996c460563c198dc4a224609801b263fb1027a047cf029b8456e030394a5900a926c8e1035b83ed581f8bdf5a42128fbf4a09b81b26802359169a802bcb516064125891e0194a3b8501ef9441284a53d1b7815805f0ee02c529503045d74c2200579d7e9c10a47de0807b8f818809cc9462a81e5a1cc4420325903a0a8204d8104c95dcb00202be922026fdd6dda07f4986e208da94c8a00eeca01102c08b5ee60a7c7ac52027167d8c05e63d76d00bf592e000a4c91486012292ab6000ac975d00942104980ab4014a404034df6982971825e8156c310ba067b06dbd1d041e707028ea4f31414ac213720a306f9a1011e9369900874a041c0bd23202a16ef0cc1801ff31fcb8de9a1dc100ada2337209a6a69a805113eec4827f05f85c0c7137e700980c20f8037215ba981d8c121142dce180cc09c40064400de485c502989a848000dcdf74006fcf99dc0d333b452816e9a3db414bc7fafe08e6cf19504c800d3309df0c3cc4126549c32122924d3c0c5d71c0b821910dbac34f86626e0a9e2f408019777d690244b4b41015148e1a617debe68c049e28143823e803ad012452649204a71b94804c06123002682e928812dd8b87e04ef1dc8f14270417a00614a01400dfdf3b8e028e0b7a804ea536870291a0f0ec10d99c3fc0128e8ef0008b87f1d821ca1fac40ef576d600754f2dc802237d54301debf047014dc9ea10059101620000693c2c0aa38d00700b4a2e91805eb0cd850a9c8d806829d95728c0f00e661e18d02a2bc04de510af003349b2741330e4c38022126402021f90400865faad634539d5780808ded9c2f01726279b00cf4626e814610a8840896b5e3300016579880e4c1f9041444f3a520a4c099691517344a381949fccec34092a06e18ecd44ad14b1518e1042dbadb68092420f1002bc8278004a562435028e9834b42da9ba4d2097e3a24804bf5c258043244385c02017868c13b72007e00b77b955028721b188015a4906a15d51283e04a861234025e8fa9180da207216088ce080f04f94ae48806742b8f028963a82e0a68428340538142240180a97c64141ce7a98084ee1d2f0c3f1fd63821cb872c40d260d9f210490c63003de6a70f81c54012cc0a08ed6c407543b31e043a24b62029a85301408b62e29605df07d87037f80e37853bc5b37809ad5fe56164ebe6db053215c1580694891840b962093023fa1d38800988dcb7828c1ac150435e31b2c11f29376b009875365065105a970251181e5808742eac102da6c157048239cb4413f09bb3000d121088048955ae001a341817814a83c8f809c206df1012c8e4940412c7e3740d0de7bc608ae63e8f03827bab101f29a2b88007851f261362cfb0104340a7610a433190800dd1f32a60a500b031001b8ee860486c7a2ec004a38a6a09f44f18601de8d263026c27b0900f81dc164012e5bf87132377d08828704c540276decce409fc1698e04fb36495843b47c14c01e991e3004b8ceae10d103140d845546f4740e2c63e3609dc211b601ab89ec1810e11add010bd194f607083131d031d7b8e98256a426dc146092050095089dd401cf86edf8cba46d2e813d90089c0952ab11d0a117dd1f800fabfcfc345c7993c03eabcb1504962ed1b827a2030080dd9f88dc0916b195e1a4689e6805b3bb572829ee1ba7009da72d2d044969454028d0730f801fc0871216fafa87503de696f58076b32c140f1cffd9e00df1cc6c0454634a581f4b8c4e4071553e68010d1c87504ed1dcc8001bc6f31c0ab212296193caecfe05170ae17807d46c2f026e528e9a189acc9060c64518f985b9ae1a88121d43b5e058d08d14041b5d5030214b126f411655e3a40295194c5129f6dd4b80848a7e042d45dd3843a180b4df098124fbb00624692d00f45d60ca13cafa23c04b64aea081cb82fc1c3390a5ae604f6faa0000497d72c81d137875408822681022e5178ac016254b9980093fd8ec0c4a0496208bcc4ccc0cfe2c027000bc5c464341c6c8be12310e5a915051fa1401183c49400b950163e08bec30d2027d6ff42868190501002418b60c184ad548c01d7385ac808945e2940b8964dba230cfc6300cfb23261801d4287680ace0f9c601daf426c04c312ee9820189faec0bc44ce7009fc25caf03068065a81bf3cf13c125401446021ed7ecf039b69901859dbea31c114d593660466ff1dd011b67f7181d92e89480fa968c5e264afbcec023b3afa181930c2c8c13ec70038051f09c5709bd896330069106dc013cc079f616ce63af904e12a69082592582d00c41fe0d400691686f01fd7d9048130bf2744102daf818098c2e5ae00447b7290d6624dc1c24fdb657804b4c82c8041521f4e824a2764c4130d1391608f259a2604920f30c81e6b9024c8fbd93376049a03f55006e8a8670003c4f41c10f19402809e6040d903ee6e846019e3e23002da9e710c000314cc104df2948801c23945fc1294f7b1a23e70896f04a51f4f302710a94d0084c6aeb028b4be071016c69f64001108edbc0131e54be01e5134cc033f78ea6005b42c66830b9929ba037e6cb4f04812e5050a55a204d0139046a380746e9c1304cf2aea38573bea52c03ddcfd0e084ec1d5703d46ec708021b67aec121c77c1e00bb0c17c04ec00450021831d2e0042a053be11eb128790c7b14311023faaa1802b41fd1ea1416f2e1e0437139388233acc28c444e1f202075e67ebf0ca73b2b381983ac64c040e2380608f80da1b0107838d08a5d1fd28c0ef9c301e0744e0539038a75024819909ac2c134cbe01a08eca54f00c1f1c33e08d60f0d5409860426004289871400de8861f80ff3df7bc138c20860082a73e5d0c3e5fc158156134ca413688492e028d0a5480cdd1a248864da154c432d0f7170206d0b15202851af9a01ea2bd8780a2dd3c1808f651df301008783d026e87c08810099c91a00650fc500cd80f25c8609afd55003421e830063c94ecb14045e0c985e136b31c51d4e6b90036e17b50146620f0b821a2f72880c21e426408ee6c9cf09fc6974c8099c3700c097a080c227e0c2d8608f142f9b021d1eb8602de53c51404d102c7400a386e5181cd3891c80e995a48824c1034230049117ac81f2084a740ac9f897a004abeee504a5240c0891341700c0b99f1834021107153008f73534020f1d68e40089ee41805c04d30e02427d6c00217ae33b071d504b08158c6e305148c48c1181720ecc400dccd7d861858a7d9402d950364023fa4c39c125862358046c7cb1904ad05ab80593ab9a2c1105422fc198c470370b1a77e708a589af1f00d54605ca009f0bc7f01e182670804cb73a100f696d39a092a820a0004f80ec781449d3c2411a93b95022cef65ea029d5e14e0081c174ec109d0bbfe0694de98503dc596ec0565b61888124c7b328047cdae520a9d7d25e800f827d3c0711a1d2403ac947080005255a401de32c5a00e2990b9e411e6373e040a614238115c0230412accb8d606d2e4468036e6d6ae00ac3ee6bc11bd279be004c94718034f73e178d3db8c82031382d4300626edcc301be3a192011dbd762c0d6d37d0608ea12dd502be6013d80990a1d140979dd37c03a103c8e0bc05390b01110c9cb40895b0cb0006301d6902327fa49025198a2c008e9fc17609683d49c03906dc25054d377828061de33d8136cfd160021e7fa54021f1d278832ac6e9f407fcaf588094d35396805889fd100305dbc3205faeec7404413a8eb01fe8179944c20cedba09545204501ac7f89804af068cf40831fd974096816857013482c2681e73273700e8894d3a01450292a040300f2d8033bd775c099c6ae3005ae93ebf022a2219002110c98d012b45b8a80638baa4701ab80e25845427abec09343b638020625f3b0be729b2e809fc0f19c0f1d9785e0040cbe9e021c6a928807fbf35b0311d142da01fcfcd6c013729997811e947c502fe9592f0087c6fdcb0b024075f8518be833c2db595b4c05c8d1a0303f25e06c045eb25a7c0949ee9c6144ade61d048e2b67e00c23fa40c080089e3c0914485320187421848493bf84c852309ba240700d3cfe01e6780d6820d8978ac0bf93ed1c04b059b0600fa7e8a402391ff058041a03934060cb4e55049209c8e046abf94b410ad262d6124cb3ec613602795604c13c36dc0fac53ca604bef5864
private def patch47 := 0xb64e40b807223a4be15a4fdac005a011c1300354c072847261a574172ea5b4712d59623f014c48b780025a5b3d019184ab0101609c60405f7aafc5010c20d11a0926f14c511a996cdf8e0c887d3800f9cfe900af24e98701477df840ea911a80409197eeee17feffdc5039d73559015d48d6c00f951ce7208b605325016c417e209c13e09e4558d2b122173298f4f056a480108297ae126c5015ba5120b301e8970118855668199489400157c443ca09e8d1cbe0b399165d885eaf4e4409424d38a07630e5940015978df05704a71740f912166805fd0c6520c5574af402b021d4d803fa6f910158327d3f01aa56fcc8683aeb5f403826e96c0672aeb530c972a574826a1e2a5031f5e80ba016b2f9a4054154a4f824935f78c53d99c1560b125207b04e44ef1e06b31a05cc0c121a47c06f60b78401ab92afe821b3d966834c5638260ac075d5a04db06b56810b4c516c12fc6e58c2756a932905830029184553e8c0c32f9c18ba2a3a8e9ed021e5a1c004afc8b8740832628c40866c4a9e15265a45f02c310f2d807ed1df5007462f771050131730027ab3026032c9c496e0abe8c84e016f41bdc82b2a180b46f442f6be03a0f1b0931f6940d8822abda43004461457807a088f380a658fef10a6984dab80edc05ed015c114e0504f55d4c48252968b2c55a877af802e7251f5013c966ca122fb8c74c08ddc563e07d2c1ad205841703102899d987033c99486408783172005233eaf685274a3524355d188301a2cacd5203ff834448244acc99826126407a07171350900bf329e2825e20ca1414b5550880603214b3053f4e8108266b561680c1175e7819b6d043e0a997df5600ec27ae4c15e0819641573155fe03368ea07808146096c0dc9a5dbe0aa07055c01769881d02b51833440c2616c38071b14434010f285e3007a4c91800a1ca774c0688fde4e157a19c2c0020924f24155c7f31c09dec682905620aab7084b4907c0129dbe84804ee257ad0035209e482a91f03d42f9a0f00005a8d730a04fa588b7025138000804c173ef00ac86b003038d8961800cccb53ec272a40bca1a2c3f22804866e2ba86ac8765f432c54348e08a4f0cec049956d2404024a16ac047258a9401c6cd3590a3a9503102b49442d40492493960a607d98b01ea7378501ccabac2c1255c01600ad43bcc90a999187902093f1358020a5a25807a6f060b0086980280948210e141554e49480ad0120fc031606fc302b294123405765c0d21ad60fcba0527484a0013b49523c11d0155c019f80c6490857385d9025dae672808d99d6662515159e601d58a31a8049cba23402812573607c8eb20b010b9701e02070c9c7c0739fed5a0a045b61e0c6b7460e82ae96413420065b9641962d34ae04c06782b057cc7205c0f82068ac106048bbb00c1745870220b438801598421140034d9f340b346737582a519f42844a1b5e5a057f149be0442481610064a2de7013c94daee077b068ab05592705a8083cb2020151c80abe022a6e7a903366916d802eb9ac3c0ef60d0e606fd0e81a0abb7775682712e2424000e44b781ac205c3702cf849098186196db8150404306007b2b4db025e5fd9e02ab9341240c4a13ba60564f2e9b034d8943a022e9beb10009a23ca0144cb934d03d0782ee02a98ad3e41145d2956095807e96038072d338210bc14641234f4d120a3a8a92a0d5226e3f00bd17fe941365791800564e6ec309cc93a278000879ed4207122f1e12ef1cdcd00ce6879c04ae07aebc100db0c4e10a92a86f017747fc402a98f50340bc955e6409faa68cc03ac2a59a864933d4e82fdcf3df40a4086d080cb02b33c06a38b0488022df6d72043b2349f0213315c98401c2a9b8022983ea217b0e89f503795917989c134fa74154c0c0f609deafc08032b842d38554b7bb5c33f1449ea077a4732e054c118708406ca617c652cadf481934d206b037a840820df1bdd4c800c6528460a8a57806045770a7a828e80d6fc05f64d09e09f64a5fc034c49995014a41c8641498a1aec0389139fd010b8eada01764058403470b2b18197274e3f001f902c781cbc084540e1e0625c1039260f90a8a8b0b68267add34412f98208419685665f03f37b24e0431c428c804524626609a629243034a5c57785abc2f19445483974813df21ca500bb5eba681ecbd64e0068a30b8c098cbb88b03940f99d0686a2242813b835426010f22947015690a9f814c443680131ca14800a62628a903ff79a02002441e99814b8ca9820778fe41a049f1a53f065baf53981365620aa04e84cb7f00364abbd827ea6e0781480f59100034f62b801bb7656400f31d9e0434f03b1b407a4f5d270274886d6026d1e37940615fa50e0854cfdea020c8fc24828f0da5e425b2468d6132b2286605322327302413125cc1480c4a3809aaaf4870d1f020bd81dabdd52c0aedc555600fd1b5a9050a45e388164c5420c13d936884153117c9f036605ba18267ac807420a5f154a06a90315305231c2a78215b745c407e5cad9e09b0a8ce0026f149bf802d293d9414c8899640356ebac404506e856818cc391b41175a6a7e061adb69f0a138a6ce827926b27c332d482b611a11fd41038270721012a2f7c7807563c9d202010c23005370f24e060abad078036d8566e0a6a274b304e4324ef82928c54f014cc6d1480a4a62c9004946365f042bc804d414a4ba85e0a246513e0b25219a800ff4752f42975f3cb80704e5e2200ac9125c0134be496411f9989a409122ee8005330e818827a254160078a3c02001c50da190b0b864628157b69af01401138f411086638c03e6786580140c366682975316920572c56ef0af48764c0048c7e45008622433c0a563649c04c358225806a16ee342fe1c62f60a58054b0048f6302600a2868e4c30354dcf8140f1bc2503dc6b30402891c91804f6dd9280262d06547041b73017806f885e5410f9ba8da1150d4b0704a01ad2b80794820240f6959d281301149a908615ed9a86881a4338122578a8809c8509cd04237142985dcb6b83033a8f12d817fc77ec5050f3683c8099861e3c044a39a24574cf7cb90896403bb020ba4ca3813c91802a095c3763a05260b80e09ea3c129403fcdd6fa017502e4d02947dd0d0165ad5bf4145047a581732f6d0b02b38825185d712cc2000aa213c406fec1695029e021b301e53c7228126cd8c5802ba9475d02c523bab862ab4c08800c2024a6176c7aae608137076d02680b57d81121ab8e022f428b850b0e6b7448841c0692c04b630a8a01f2eeaa301ce13bbe8677a101ac30a46857202531c444051b0480381fdb725a00c24cce680920b84dc01818ca6f82789ae4b806a21db6003bb05202050533214819ec090a411bd869f2071cf844203268221a018f3519fc735cde306089a22a9501838ce2400ae8e2df80942229c8139d160ee0af87f6c18036242d704004a66fc15c0fbdbd02a872b37061e3510241044cad58002c4fb7d02eb64959023c0c79800b69eb3e6099a469cc04ed3cc300422a56d5013fcc085e07b8d49c905092143205398b3d7410315cc7000284fb7b0437648b1820730979c0e61d9aa4043ab630d02e08402c021e34528012dcd6b92095436e1104066f836017dc160001404a504209ac4ada0045d5daad80e3c542b40595fbc60060e0633704c249c6400a044f4e814103617e16b019f1b0af68260f820db6115c044e2b22419f650c9d007162983809d4445b852c84f3f4019aea29b02ca840028265a381f009c61326009f84e008025b8742e8121c3937013311118e103a81f5c0c98171100d56c232b014100e09a07d0e24440cf62bc1b0518a3fccc135cd4a780820c99950811727560084b79af4309c38d3c05004634c04902310e01ef111b2c4e99da89a09988882704fd15c3f0212293870a0e62e10e018420b7500f961580800dc157d03048a353c19d26486204323b731967590144802de2d04221d86176502318569000e13e08ac085dd0cd619f40945f02ad65b5381779cdc640f189ed9e0258ccae404f21666590d7320b8c08ca1996409e42eca704ed0da7b8025c117b0139c65224094c669bb04105dee505862b9b1027d20537806b4d5e1d04f50d02601883ef3600ea1d306437e66f297020158f80048b2f7bfc33c40810819648093601424b39b062b84096845cd905c408eaa992002e55956282691c41d006022118029dc3102104ce152b7864383d85827521527619c4404db0c016aa0c0229af50d010917a2fc05bcfecc804923ded186730c73080b7daccb8097a6a147015988a360526c0b58802ba2418209bc56c4e14924e468864728326402bd30e6600c712c2804d3228928214b2412822e1f9c1605d42af2402af81405819a3b25dc11696f8b400031240d037942b5f81f8b590d40e85c224a1842c1937039473855024519f72813481ba6419348b91c04d50028e863b02b86c05961d92009c21149b041066c0f866619912469da0894008c24922901417faee045c44308c08aa110c600e310878031b7b0560212b1a0b00a5474e6213c6f99e4013e2d1a88211b1a0e41071881fc0506d86670477316f402422135f0024a102f807d49ea3603c81cd5b82488727804e01a7b9e005505d99047b51a1482698b63883140a44603465060bb04c83081c826a81a3480b09fb0b20378e5a5e04306003c01d587fb202cb1da27e19b027c2b0a4f80c8a01c691fb400fe59e87815ca782fb04873d4c1026713807c0e61c60c000e410f5b21c13979b01c31aab0400261d096013e7b33e04c92b206826b02a17401edffb90136f09c7a0cbe2b67681d1b8106c103cd0cb605081cf2e1904217a8826982405c0825f2372097a3612d00562f5a5862f9578140e79c00d019a205c5b04a6134c580dc41f348062a1487c18a431629049b3d87f01fb2a27b80de54acde03ca9d30303156c8fd01a62cc9a81244a233a193a7f0aa04752bcea0a639060bc4939f22fa1654ef86101160c1a80182207b70077975d9c298a190c303bb6c21f82152197f801a4a569214c82072c04c90aa218091aa9bf00a69f1a2a092c65552017c4f78301923ba2201204a4b5a09861049b132475a8101d42a68c80e9c1756c092481c93037b09967009fc1843c33003197a03c64d734097d83c0001e9b411ec085c27668075428aaf04402810d06149968904d11d28360740d94b40c894165f85c33703a40468736881738da835101e71b2e006941f2dc11b52f04c18a49d51102a47a68e01fbb150b41268012de125f06c9d003e06fa4020e03e934327028ac2008d06cd6044e31cf0814f3a76b83025779a401b636b410c814262902032906b811bccf31800ad0745c00632f99b01a1b9807c10c9519fe10b41b74208217bee3806cc190f431b12082a003864b3102ef5833f8206a167e80cf9c2a280792c94ec02dc4b95b84ec39f82c08456cd6a13743732f00378301f822b26526c11888838a17ca3c26a02a114384816e06cbe40d15c68d802a2947010ab97963902419db2a00e407754c07dc82e1e00791919d82469a82ac0c6dc625c04b8d72320257649358575ba7454015a0a06405eadf59701e47d09c0084858ce42a0171d1a12befcd4d049431c1881653c30a4028e00a5609305a814002c7271b023a9c14742951dd30818a696c6d0b3a7182681cc2c47d02bd5b1b840334e122e04932ca4a80b1b419ec4e5881d300812b5473042d1510980a59a1c7c0225c94600602e945f03b14f10a01a1b0180c0d54eed3603424332600ad1959a06431a02480fcd5cab814e0cde44048a1d09305dfa817e00989d1b4405ec0aae5009f8102a024b9140d412642498a072ecf4c1045933abe00f7b209e026e455e4608c47193c
private def patch51 := 0x3349300604014e24480dde2b35c1a5892def02ee87f2a824ebb64182fb4146ca0420233d503bd79f3604e54db21c04c9bd6b40445334e5026a95cbe09eec4c29010688ce9205c4d772d0cd73db4d80934d05a405e98cf0207264b78009f19a84d028c3132b80f96238861a9e0b61304c3660ef84aa9d9f300a365d17006b1200dc052f36f1081f70b1d78147d1dc08014e133e10aec7777182988429141051b250e0728623740c3566b4881aaaefcdc054a6629c0036d7f64058632a2f027fae76841600bda0806f4a6b4700769be5102ca8671bc30312be2e08ba4af1704cb68ac801e1c510a0159c7136e03e715e7100d69ae8104d4cd133011a0cf60413c133c700d743ec2e041447698015ac6d34c03052fd78034a8770000dfb72d243419673480b260303904c12f95c8477cd53f00c61c95d821f0607d10cdd64cc4025c081b48051a5c34001bf36c190c7651b5882c8065048121cdbdc2187eff8210d2c3370b8587c89424439d0578006b4e76c305852446285b4c6e31009604578012353588505214b8e285144c01e013e81c5080b181f06e10b0273e985ff3ea7280fe60da380b0a4c80704f865827817419ce640fae1805e0974d7d561578322548249b9e4200f09ae56c075e57f6103eb82ea885abc624f80bf996650026629fd1038b85ed88a6c32c5440a5811762008134875056d2ba94021325bbcc498dcf60e013b1c24d04ce5eee68e9fa7629435b4dc0ce18d29c2b605760a092820740f174743162a9a08def0c290866968c401ae387b0800825f2a217eb064cc0bac806f1863332e8e8148c65c5204d4297b30038789880071c927d00d9e318d208945a705055f3de20897ebfc9cc0a7249a4402092d95f00382bde3825f3651403570fb0c805a4d870c0aa9185d302b29873ec1438f241803013085c0b247894f021cbe039c08c606544004d112860a5e9500904884c42d40c0e004c80ace3c939057817a3502553780d41249c699203f9241a8056210eaf00a9c788600e5e19a920a9e7014401175d3bc017bc81220081a5903617c48cb180a378ad140a731e192015dc0d83209d6c580e04976d8a28248b1a7e02c4a399b40ad4414f70b89826e40028498728106998cea05532486b03d77b4f0042fbdbbc014406d460034b2dc8304b2630d601b9c4b3a4004e5f9a20ade2f8aa03b4848918583474320315d6dcec04d8b1b5f05523ba588650364454081dcde0803fc98f89014e489ce052346b7780dc9d8ce6066af0a8404c56647f811aa1fe3c2ed584da405122c3a1042d746db8038cbe08854b4bf382048cffe970d6624a30869318c72c08b6353c017d87fb12040f3818480bd4a845c06a0a8f600aa86bc1a13a784a7d00314aa50c08c64e134090c17ecb0233918a485d1c0c610143143a64050ac633002ea7e332010942c97812b9a21f804fcc273803707c90f01daa5fc3c353cd885a00c12b1150af18da2c80b115deb42f35f6af407beeadf90b71173ae01648aee2810a1c43940a4e7f14b02568ecb8857c45158c04265703000e52755900c68eef3825fb23310001e5802e0a847307e002c94892028d26e06c2728edf2e07c28cefc055b1243e826a1d68c8261247ac2071b094d805164e01080654a8308271e4d18e098ac2cec054726c860a6031c2740231c2628046b23c3f018793e60821ba0cb24069e4925a009f0ee5912ce8c689868b14e7341534212141aa6020c20cd711b2b84424a82000261eed94019834bb00ce95628d8021b5bca42d6e1722e0a468c01f02c26db6d00e0c923b0153c7907205210d5f202c2892c902a902102c02be4f9c200ff22d79003a94a01023cb6e1a81420b83a8003912e3002758f81e800343097413d93fa440583135780cd65c25382a381b3e41520968340656ffdf1012793e1082a312725c0aea319e008bcb8628050b400b881bdbe276c3109834540882e884104207784b82971e2088148079342113e2b7ab0523104d101c2bd778c2029e15b00a68690bf0c5f5232e82563231c80d81ef3f4073af6db703f06fcfd01342d5ce031353150c0a8e02cb90d2240e05063a25598008056968e04971f013053532e2f8669a806401029e40180940c8cd6052e34c6202732a336c54f0a012a0828ed0f1053e25a0301c0c1433812d5662e6112cf8eae099791e08029b0814801015e38180a744b4971d351aa8a085042a94001a205cfc29d6a38d50d3e21404018fc136a40b3096edc155ec370703a57f86d004a49525014e81c1d215a3140e6041b74e7882951a720022f64a852072f01c810b598406c02710dc8580de9f1b602a305c561047e596f5012b9fcdac27163ca4e0766fb105051d3d61781cfbc96e0015e4915a052b0ddaf049556ee6025c9778f01490d296c019a82f83050546e4985870f5d6c14c02f2221982b50da02827f31d821538f41854e84b890002ed8b0c04f64cc2d822034868834dc2696e0a6e23ca40c0a736a58209b6c6d440ba17c6e10bf106140b3185e270a7a26714c130066c800559049f0019b413bc029b0692400eb9f59ba19f65b9ac04ce05f1680e63fa99c07421c3f4008d2346e082d77163816cc423b40eb07563a07a875aef0b8e798d680f14791b01468e2844033c3039113770619b05a641f18c12b1632a6005042398012e8fa88069283949c690e350a809aa6bde708648dcc001a0132d0409263218c06aaa02fb040f49f508511129df80f4de796222a45138d091b43dba81c3013cb00ae4706ce09ce9bc01024f8aa9800b4bee9e0082e339e2008718d99046f67e408148269ce86b45d4cd800d0ebac514c855e3b0cb6c5867812c4a946400711dd2e04da322ea8621b6a2c4124cbfca21a3e0b513019e8e66886958410542fddd714e0918c5043014a86aff820bb9425810a4495960238c771e148b0dd38829384a2a0003639a6e0704e91f004af5986880553ed9f01221373ea009f1fca1003c8e893841b89de480216400be0a302392503e50e17a8127a62d0c2065af5f604cf154b00d140a09f82371539f413f1050ba0a1471880028362f7881aaa97b9c0bb1f53da117718d7602018ce2e046abf899c0716193be017a6a78008cc201c606900e813c0c3212152023b08a1d050205ebf01b9983c64141835ad805ecd0aad0bd00dd7e0011c7c14c04cc6df12081cda96e04725f0b105f9ba810c13cc203521a3e0b49b03d056546825c2b4060121d3dbb2071ae65e0031d7b8e88661a981e828b0886e2050ccc2da0c77602928a6e1976940399f04f8092ea598e01158aebf81abb739104979c952e03bd0321805051aea184bc151dec10452dcf802eb15d570bf60416f012419bd78060a10bf8265a4bb32037e756dc8a8098e2c80c72098e010ef1c0980cdf16ade01db292a8c0d556bd6e01911c00600db8de32015e43125006da3014e046e8cf44051211654027c12c51c54002128c05ba4ab4604275371c81a7ac7b04285e222700806a8e59143551918828282748c03cc76f0002542538001316ad7302769e32bc07fa1bb02026d1554e03eb7342301dabbf05c142c7f0b01094f0e8b0057896c202532226b4542c67838076e676e0041c6d21b025a28d0100e4c69e080954695e701cc89690008bc613200c9d92d20007a6af6f0025101bf82761d412c139cef1500818da4f404b2518270cc6c5d09004ca2aa4a0710826e003587a4a981bc29cad42bddcd46419a27b5391abf31b9e02490f28b806162e09215aeabaef009d876d380ea26ecd80fddc00e208f6aad6904e6376678249ab72c4311cf6ca60636f8174025b6216e0034c620c408621c2442858c418204ee3184d06408ce8f410e1961f60a042302c02be49f888539b919b42bae06966096e96cb904a8171000071c524506240d8ecc00e708dd901e9860b2021b3105683321178f00834c19b004ac4ea3f0261a2734429b12164802510160a08967b92a022f0cd980125105b7408eab7c170c4a6381c0045c3764413b0bd05809d6530d10346259880057c237240a420e9c4028af5e4b03367c07989dcb9e20413c08e1240507080d50478424f181953ee0701398c1816199464d5300f37a52a826e96343013d44c900090ea491a0ab50659f01db39c1e813cc479222764256df00f9085b6824da1361007e0566b60284d7ebe0b5065d27027983011c13486a2d008667025904cc3d02e017c3f72f02caccf60a1562e2a4304da0f2a480853e58b01358da07c0511070510a110e1ab0156b4ba0c12c91d08a099c74c550c46610348c7043359c0dbdc931a1672f740914bb4185e011ab36ad00b2dad4cc07a4d854303a07441d82649e20280bf49163a06daf001704d52be77864726148420f5f643811d5019e303cd4c73785d0b9c19831c15f0cc19d21f429147e540498012b2fb6c00be1d260055afed2303337b0340012c4728c0918abe7e03af0ad04026b8361484a941f6141114ffc3601550a17c03ed07f56020d3310d41398298a605eef7d2420928788682708ea15811f4b93e609ae3a4f8015c605740240a902142fa1a4a362782cc9b50ba253735018aa6fb3010c98415a35acfd4a400be50d9084cc9bcd10b189638980017019d60c44518d504eb40269807461124202a900dc8040b6488702182f24740dc1584f806b230af40c8e22aeb80a1c2c4740d29bab9809a211508024964b540a5b9d52a00fa103cd802890d0c504824fa0a025521104446c1ff35e103ef721c00331c5ad819baaba64131497a1809ae188ab02388246f8255812668123d02aa002c47273f04021fb42824a2461d4096a059a0089c965ae0b457725780f43bd86813485b91c140b00d5e021d7272181e99bba2412e483a7800a50459201663ad9c8563bed18c0e30e7d6406b6e5d31183a86e0d806dc303300649f0bce00550c8c6005c86c24813f9e5c404289cd4ce00402cf5601216056d01a23756d841f5ff38207c0b6dd6003c7bd03022f1688000a606164a03c08332102b566535824c1725f009d08de5019462a18c00668662981cc892b1c0339ffb680892ab90a04ce09c2001f22d474426c1fd32604fcb0ec402005537505de1c6a382a8df696e06cee4ce90cc51fa3a80f538f91828bdf82bc05baead970493260c7848541058406408168609243f99c04090fd3804f8bff5206c89dd93a1300f85d404674f857824a9f7330018936e2808c29c8fc03d450d0e825e1042a40d3dd18120788192a204be1da40018e3b13d008f5f924e088cac877046433ae30080352a54108d74040079ad0c8f00df81ca808eb96ccbc5280a426a06e2e2840088d6d341804d41e3b4019a130b8081e78e2919428268a800639495c06aa02a66097a32c0f021a5df5b05823ab4e4080dab4dc0520f395b09536c53f04c63cd7a052290493e097a07890085184a0a802d87bd240b00b2e0427c4cb40703ef1193c8186ac09fc05320a9bc23a8f19db097d8128d825d8061580f2591272030e79f2102387f825165d8080d82715ecb66010256f3c00745b16f0012c1f20c10cc9843e08cc93cd2047c202d301473e02e40cad1dd52029cf99a90207786e2018a019bb80fdd858720163054e803f741f108084ae0b4c2fcd868a6015ccbea503a951d1402202505b810895525e0128adee803083076f01e731b4500ebd9826605c489ac802d77864480729dfc8c30713633602530486f0cb005e000e3f9ad4b80b95cc2e00296d4e79044635ee600ac912ccc302c54c9217e8c00350b863eb4081163bf68012086baf017f6a699b131e7307001bfb0f7044a6de8168030ca5ee30c170db1d820bad00f000fdf92f217b23fe6e0b556fc49820eac22040d29c384015ecec42700698242b813e30e9b809a1ef8d8094e1887b00d36814482202773581120f8b2008ea77cef0445254f3022a1507004c54f557017444628e03ca5d8b2064d91e1500292060b008c68ac49042d5206880e5aa4b3810a4d13d203bcfcc8a092a80c19021e2673c0047a030920784c68bd0c7130aa2802e3639880d2dbc13008d86e92b00207bcca81c3132a5c0761e92d60864a281201d77de52017f3a00e83238ac05204bad2a30
private def patch55 := 0x23627120602d13904f0c4b5ad64829eaca37c00026f26c0b380f8d301f3433de86b81386c02d4a1547003fd3549b050a26140822739b8580ff4ec68607a31112f1d7410cd9002d4cf5fc0755e0e3e12b720e4c025b9749985b344579814c938364074b14160016f76b97805d30be2c483254b7a082c897240588164a402ba93462412d146d00079cb6b0f028e8e50b002ec4aaac16481b1ee1316fcafb01df9a80f8593c931cc4ea0beedc07450eda505531b0fc8273b494541614bd1aa016b3845304997720985f443f0b40d5d82e5804b53047004ff66a178ab99fa2902c4a4a94413700b3d50256783810251ba63080746669a8045514a6b058d268008ab700569415e413af00a90a581f058b2740782ae0f273c09160b5641908e05c1051856cc38285b1523c4ebe2b830094e7a2bc04c057521829b9ba7dc0c284bf44064f19da000de7c38480fbcc4394152d351e8081105125000e3f3e206962c632013ec5d50615789db800d8b0e05e81e6811d8c1634570ac077512cb3042b7091e8600003d2c061a60a9609c8d08eb12b77fb530066cd80dc1221dc91c0afe1a92d05255b20e01a2c7837010a0e2638021f3194004727964500b84cb38815b89faac00b415fd704394337f824938e540749955a5200d3344dc057d2a25380e14c3374160c8a81e0363324470553212e286bf15306c0ee8d5ea60815048db14f3654338017cd415c4516678800a929a84303d362b6b810d060f0807820757c09329b68d02da397c902ad16263421026986e1af6540840cf02ad3a006c2b4e5432a5a6b4004371524f054e48e5800249a2f18330404d700198d7b5205742c46780eabe5b9435eca200c03d32e8e10a739467f828b2a55840f96109de0af8130e3055f202c0854ec8f5340406621fe025f2e947057e18e10009a4b952800ea5b2ea00d0b5b87047b12b77820340e29414f51ca780a2eb481610b398e6501dbc3a24c1194e25c40a7c938f7015988f3c05cf43f3ec0dc1afda0084ea62d101ce8d1158255b7823402063c45800f88cfac025a95034017dc754cc05341df901964576ab04097f09586a78eb69c027438f96126b26dbd0d790363881fd30bac80c860647c08b8ef0fd04e71ad3c029d25339cb1941e5f218f8012e7085998e020239bae13853a061ce60a1e8b9ce04b43334c0066c11aec2e19f7c2a38642e314054147c261198c682e014b1408400902e251b042e5635a017ac7d18415c4448de08beed4cc04ba2c34b00214c0274049e5924c1882f3cc104307c22a0099c419c4335480cfc0908e5026106f72990827101f9d072b1a7a420a8a8688404028000282a08b86cc13698b9ae188ec0e63029d535b080c6cad4040c0ddd546075e1eb52050135f0c02333ae08434115e9f80812fe43f0c5f0d777822214abe00f64a166c0896166fd023a8273f812f48851c12550d5120a4a8dd4801278753900c349d584468a559ae052b2341903e10a79c021e3c733005581c77626ae8bb4600a395c8e027aacd410151cf881202131663b0af98e2040a742936ac159c0d80001c9231bd007296e148607bb669400042ef7a00e8c7b55006796a2782153488b8112ddc04a129b2b85003df1319882a997514c142cfc37a0a827a42f032b7913580bac6581411e8a5d7e076ad169501b691ab68692a472d40fcd91d00107d2aceb103c8e0ff002ac96600347917a6601631264c053b294b5000fbb5bdc14c50c95809eeb10850d234a826005ec5c8981468f431c0a309bc8a00868533e02393862640939e2d7806cc8233d0c6b2d7618455c9b54c045600d4e0896e256503158b803087e819ed02bea2aa54075f060412a8789ee3023235468011585edba19f88f5951cdb5a491802ec09a7002059868003ed24c9e0a8e8de91020eb2392008b031f38018d27511034088a36029a9e100c0e560f0fc0aa415c810b0258d9001c2b819ac13452fbb00a6276cb804c54330e0237b782740cfa11b000a9e19ca0032b12bb381f43ca5bc0bc5fc458044ad171409078c4fa85db1aec800969ead3019d26ae01014e7237d024d3421640ee6021261a40848c203f175ad28159466350149ce123000c2bb755042673aa4809cc199bc0f0ddd3960a04719ad004e93a4f88cac9403c0f75f21ae03e72284a04675e50002a38392740d4a0830407e6d02400c7c1a55406a38950f851edad13a11012705904816aa24825931205414610c93c0956c647d00497b35d8148af0c8010c8a7db216090c96609388cee2053ec565ac060a461b414ac4d38504c85b4720268ad02c02819ed52c23631cd7003905956a00fa21edd411b80d5642a38810180997045ce80e144b7b4329565b3402ff151e3037f8128a86a006b03006861546602d8e4ae705312387b029b93a06c148ca328019c24da0b03e13197f082f4864e00c1a209760a066799603c52fd8701c0bd57100b8deac8e113ea0f6b004080740055940982806699164a014b22903035a10fa380dd4803482cee169100220fda8901637ab53850f46f3ec1334ba43202af125f5015f3f7c0026816985803dd24eea07b8d8a151504102e10147461034088973e5a0a72150410c8939730863eb3b314713d6045c06b6ed61b01059125e023d06ba5c130cd4c2a01912306804dc5265f028c8045c85079bc2de18ae32eb20ccf3fee9029a81d14421864497c09b6a24e505321902b09f13906c42d29f6b620728f914e09778e0a68126bdd9a413c0c536a063c7873903de4cb5f803ac8a1bc0160d571608c89e23a040f6311080cf40595c1480b2194096c9e19f02b289e3c8144c5912c3194bdd1a07b46ceec018189ae282232da84412c145328188cd0972043e6ea4d82871e001812113641408669d66b03355e9688201959b7401f53b6c409589ddae03f1153798068c744f4085a329c22a36618210b935955b0649b092181450302a80872de03b023a880c988a2024e4013b9228b80a2c6247b03501f19b028f0fa35c14a00b0a4076edaa0d02a86b15f06428139d0097e2c81a0804db990037a7c2a801eb13ebcc0afa208e20578eca5f00ed6b57c80f4c6a14c0e99c3bdc3a3e3989e0221868da81403ef8801428bb20812831dc0104ea2f0cb029089610814880584a02203db890cf243a19062e1d99b028613e67e00e0fe264016d8c8978256aca12c147c1c1280930ad1650030868fd84fc2ecc680640e7ee0120ac7f15023a6976d802f45468029648fed402f7121a70cbc1a70c068b9380182d5df9a561968861c50a5480504014c4451900d4a0195402f45cf7b04583c73505fba7ca2013750fa50090e4565b022b882b2053544836840695668a02769a75403a47b025002f47329813e0ea16200c2d26fb03897c45006890a2378110553c30097aa28d20b937b655868983335c03de1abbe15370955e051613a3e8653ac018c114d81b000062ca70b02414db9a80503b0aa002f20248052fa8735d04db2aad380ae46a08013791614808748f25a01f38aa6f8221884a74014a37914337a7a360148e5a87a8527c4b0fc1089b416000d9189240a1e89e6182839590d04351e8cfe081cdf8440caa07111065e8268040395d0d5e064f0283105032c83c827602e62812e8a83d4171e00f0c00f98d40785c3bc350c344009076063087b0e02b185c4305b028fb3013013a04419e66d895048f554a282791c218813b8e612c05010e863001b5399f00bbc601c0251e2d9fe0050f7e68047f22d2504a0c631a404e61cb56059f09011015d7b131880245c48400661f3580576f4e000cfb1a68b848f41481c0a6e1887204851089f04d240e8501168f6d88128509b70053c63b43018e8b43b81449f9cdc0479cdd4c0774eacd30923465a905323aa9740e180560e03511549410d7357b501aabea00807ca09ba203db0f53904d83689d0134433320002e2f16c047a9332e10d887ec1000444f4e813b4c889612c0afb2014062115780b44540d42e55614fe0744ecc75033c798b182228819ec12a122a6800811056404855289a85f5ac08c84201ff43019aa7982100138aa578118817d601318e2a7415490154f02375778004a29b3d682ec1d104805da4cb280326794b9827495903013150510e03f60b75c01c947b9a821cafd51405ee2411e09e03284d0abb8202082410c287c13b825960021b051cd0b775854089a4014c30126cbe39c3285029da044f588b281304194180d0961d3a34690198f21f472f36821232b2d00f3daa2e409846813904a535acc8467c4b0fc0e98b5d9c0686f540f046b54a9601cb0f6b8025b1a8d7607bc79a900cd62b66484afc4023c28d6130f20204b5f05027a56d72822ead81ec10b98d08609983494b02fa7dc34045044706c901d2f46a05c6fd48b04e41380901c727ea2411a8f13d2091e391ea036115b7a8225ae925424062010813b81db52039e72a160106c0362006c5a4d5e0212f7a1c04041fd4682152837882c41f007e04390315702717d2c98213ac865c11c15313e096c7b89414405ee0882291558c01354069f2078edc48903ba4e73386212e6358129c80b48071046ad90c5f5862d80d74310680df5bf2dc287abd83d04dd09411841339b9d4076c88e92023f0e80c005586a7e819bbc90544fb980b4609b610451049b4526a0085c3a05c05210ae6819963010f04da05e23822408a91c0b45eaab2017f0e88c020e800bb0418142d546f0d0e4fa04a4eedf904ad27eb405abbb02940e1db42f8012cff5cd0b943bb5584f8bd77900c8082dfc0924269c60c670c50a81713ce5000af1f123a016f08d400ba16b0b402571de0b404be1794007e68aa4504ca2243780be4155284e6823d920992164db04405ac44853b3f640c32884d32003163934902298107c816eaf1a2c10258e80a048e02735011b003a881959fab4812d8852440886b383e0057862220147b5196450857d8e00680a26940bb324f5600c2c240fc04608a69401a6a470913a10db5f02192e204869c9225ea036e9670d030c4d95b81efb410040df1c11e2040ca8ee802d4738e1025e83140c128cea1261364f49e60c6b086fb81c4b763c801bdc44d8098a0507a03a0614ec85f7af75b0227927e36076ec819003af591078178bc43c812b4c80c004f8133230c181372c812c808ca450d84ec6e0273064ef02b57c206021f1c87cc07b5d442214d0dee25023f77ce3025f053000102c47cc002d0d7a7e02624ff6d089c2b4bb01089691c2104307cc1026155563855e3d907c0b5c80e020640ebc7203d06720204c7af3b0c02460f13813b30010404b611a4681d3986a480ad86461402f2f09f014a23061581b8069b10503d6c1f800c4fa1b0030155343823124f2f4029975d9c08a69ec40035b642f081bf915acc08a1f22660502f880000e7727200512bf7154035600a980245009370aa17b0170c6bb08ae80fbd850c800c6e4644025377cca01829e6b2821b9485ea09104f15004713b69c00ab856ce01141122ba286aa986203552436181fd2a86380e618c31c073279e78146e4147781223eb15002d2090e800cc2c73b04113fafa00db178c7c09f1854e007a4c6c19020e7d0790001bf45880b50495ea02f4cee7f0b4b3f74d81193b86780cfd953aa02e70102d03776c80486399ec308076dfa9163520db9f408707e0b08488bef54407f83ae3e01ac3273202294d16a80bd8b5cac10fced344069e8e67d0c21482c700693b07dc0aa5d8240111a6df1d00bc03399001e2ccb2c0ff534352046eea9a5
private def patch59 := 0x965005ef005b26d22a03f735c3c08109d04a81c8c731940d024902e009ef831b00eb9c07b86064234a421525eb9023210b2c503998d63a0455ce50f4042a7183009bedb82a0bf187c3a86c112653c0e7dd155219ead289a04b673e0a825f2df8f02a2cb477208d4f84dc041f4598d82ad9bc6a842426e9e40ace64993138f89cc180544bc6ec0eec586e20afa3c16713a88bc55862fbd157c344d889463b263e05e0956960e7021239092014b959a8618d2ef97d08ed8316e80f0a23ed436502a9301a28a7dbf00cf549d305a54725286a1974eda11ed3780109f67a582068e20286c01e26f1140a8047a1201da9907e82bf8d55200c05bde0a07b30cd2d0d7e24a968054ad7e5434a961a12038edf3410d4d03cfe8188c9221014ad679781581288f003ad5d98681f8bb39140b998369214e523dbb05076362e068b30009828211c752297074aae00ad619c082b520d1d413c481518103d36c2e05534a072821da93b70013917f76056718a0a04b70c16786a804d7b412397fc98074acc6e803fe830900a9aaab2f01371ab83406aa6ef79015d95ed482a0a8037436240095416c6e16cd1ca16fcab063c97abbc255e6810c0355324ab192540ddd8280acd640415243c5419b89324d106c80373048ecbd5ac294645b80358527c5b0a9948bc608784d12680b21e9d880afa29d09029c7d75d023734b86c5515262380aea4b10d040b75b0c02a3107784014a671ae07526ff5509fd033e202c1059284253a6605e0686bc32902a78f4d704bba91e5c135413d42136e593c008fc93eea02c100d19c0bade3d780a60625f20d332cafa004b4cf034054650382088ef88a1028c8af0c00da4bb4000b01426e00b002440008308036e02bb1322e80f2a05b3c0730a5f26057f0443c8189c2e8600bdd07ef804bb2b00503059045e042ecc14b4b598af25c04232dc1d057f0122802303a26041009f92ec180070b2605312aefa001f4cb27010a50460000392dd68011632be00289abb47000da6589a039a36bc004384ad6f007945d970131c4e54a1174c97660d593788e02b89033940d8619b6a0705140ae036d8b63881fabe66982c4a3e090056501a80057a0ca0d01dec2946025466180c13a514a500d155982b0eb81491b813c8c44a60ac86c810050b5c00782b09c3150267255aaa040f10a5d04872556b088bbccbf40921f2d8412d8eaf1102f3259c782699e299034592cb3408c4ca63108da91ef28278b0c01414a8644083a4c685e101a59741b0157b41c801320be50e049f20d9c0902131e3014fc8a4802b2c2f73622911da160d5b3a20185404587fc140529ba826731a8000472131750465cc30200c94e7ee208f4e74d902168274a865bb5e17c317d7d4b42a0cb689803d1155a405a63eb92400d977eea0216677b8055939e2282a2203440150908210161b14d96033f725598c87c449c8098a4f0da096a5f29702d6035cb019146e04c14d8393ba0a4c9ecca0943976240128410a10049c587820abc279400561304019dc7be485014a45bbea0ade1383a082f96a8a0240392230128152c7417b5048ca125454fb486b404934410d5c9b8809f2b982404187da280641905b3434c03f3bc087876ee80aea82f1884394b43f00f320329403f32594c001d7797f80ef4a7308017e5627e07590ac980a81375c7829fa1c1d41540e6064105f2e8650d4e3ac080aa207466410d92359a105717a3b030b8b89e828e0de7f81039f789e15ac4878a01879600081d7156d1006590bf3406251a47505025389e008b368cc011a9cd1aa163303a1b0183259d90253a509504874d1f380aa45210b0a679223b8488bc8bac1240dc5400074bbb69136a85aaf86103bd59004a5e4dd00182b7f6d03628902e002acb32a41550c300e177d0391a000323bdc014609fe60015c497760a2682d9c03ba46b8a855f4743e00fa1a9cc831392b8db04a6664a482b084810013d8aac4c09ccbbc2904c062495802f010ee8444a5694a09b42626300569604e090e4557f8347862bca13c6b4b5e05264a0210196b10bf02f742be6009bcb3150048e08b5c01274834b01128bc5be0ab6260a0017291cbd825418fa1013717997404572506e0c906ca4c8a27bac0102179b664e0ab802074153e3be1e80264aa34c287d98e561a409545d04600a56d81d63b486801547376816dcfa5fb003e9564e0177c5e400312016dd6158c8276903e70059282800de84c10b46bdf209c08f1e1042215580856f218d7c0bda2ba280477181bb04846d4448505287da811bd833f818e0df89e017692a9009de1efc5c04925207406c90dc100d3a35267024332764447fc12f40026ecb33b04c06186100b54259900610be73c0747058341816902d281e43409d80761a2e401012507a914dc1812180ee4567ac0730a0f38098a7ca29005d8652c86183ad35431154c4f4000f278e00ad98b28281649dcd9c0fe9ed91c03f519da801958f6c2067928647c13994fa520a5e758940115187d482a68200740f75c6402176d0146700f68c0f8828fa1c0e8231455752070307c3404dc55e8d010e45471412d18988003492113109538fabc8539c556142cbde248409b0af4f005253a46a85ed87dc642e41ee36c07fee41b408b76a38f801dc9a16008b919ed60a5450d381248882eb867326e54c262ccd722046d1a1500280125c1802d49822c32c473ccc19ce9b9490b2d6e54b02a103f1400f89b741e10e09bb74032870f420146269d3004896d69e28e4466a3090e539b2003dc95220108dcc240066097b22021f185c6868c93e5d01179b884002eae5ee1038580e7882828ab724013a005060a286a93d043273004886a48b38442e5a862c08848e68a01c520bc80947c611600e81fe0d403b51f4a101ca8e0a0027228f24028582771609a0afc3e01da8bac8817b8e1d8064f1316d806c306c0503d022f86048739bb780dbe0905e17b8f4c3504764c71a00a3bf49f813549b4180a545443c053211c478463a0edf404b64383203f247f8500e690082050f4525f81001714c2098c899c501c17f5300120a0ed8013693d1f4178e22f0e09185aba18199b2cac80d15e1c08013321c14018885d07823105da8c0b19b955219dc8254f03528206f008041293c14ac079781182f3ea60bc96432c867326e12c036e3e9f0088a4beb1027a81cfe849a0dce44060e3a1fc081050adc00755a5a2828c18f29802de0949e01ca41f9105180a6a300aabacaf4146450a7009f40e9b504c646cd181954055c474988488a09ea890ce04c74f8a081ea2fc9a0012a418b00940bd41a010b193c8008721edc00b5903e7a0684f35e3025979f3281c73df4c813114b1fa09307ba22124c84ce5803a46c540135d3e87000f31ecbd10ca8fa2985cf3cd52444bd166d200211f488123237bb2814444c244122c3d4d0383caaa5203f0678fe816625dc9801123e0b006b90049e01d7886ce0e6f25903c14107a2ae0246f568803f12f76a826e2244b0272e3297a069d01c4300a58f00c009dc73170337c1d3aa03f628b7904cf4c07381644351c000b23b0c6125eaa34100dc7914a01d63d024000995168e1448fb237049d558a282552c205812b094c3c0846ae63003fa08b6d023931524813d82e3001154b832d022a383ae0221b126300da5e92d201a4c571303a65ed39820ea9f910325cbbc5014b9101050107874e4016442c26805262e246151f0e0c214231195a80f644e4582f95c2a84090481e100a238a04301f2b9f0c408d4906ca18c6a41e60b302559581951c9c6c47da2b86e20c47936b00f18a0b7817e92cce8291d7adf405eaec21f042661edc81b83af6b003aa348262614cf68f04a84f29c05f538f32811a189028186c6b28103d561f120210b2b614046e301a60284ee68a09e147da282492486dc32556111c097a9c02b046e0f73180cf3a0a5c006613bca08dcbc8f20ce602ac1055842901c4ac6072c2031283f540cec38612027e001430049817ef2047e4b35b01348be29026a8b36a4292dd3cd024643e35f014a7cd240635aa56740e0543d680054ee28b0b1c101968425c5842c0b4e0b97819a686861032f7e46e00dd25ecec2afdf7b5c01211591601b18a6228c3f41a7d413d8b302201571800c08e84d1a1822b2e7574066d2fe78002d1590b04dc1acbf846fc5e01c0860346c403c512885036a3c1770063b66b303309200c4099287cb504f52644880014553f004ca2c02212b11508f0c02686b1007344d4800a6a0c22604810b11702713d79a82629bd58010f59602a02391587700498ae5a80df4176f02b8ddebd40206faa360c3864e6006799171b80ac95b5d008688c23a017589e2082372e313c3394bc94819d6568590c6c38f0c8917145d400ef0cb58e199479ce9144448d0a8212b1e4e804522906009e82d85503ae6e0c685dcb9139000046feda03971009c04dd018a5016ec032c4108d11492192431a0704e13000e85be3bb2b410f1363fc09e022480004f8a04a8221b0e268335c6c29609349d4b402ce67343001abfc82c2cc9ef94e09dc2248003747801902598cf6f011897081a104f0d56500d07ef060195be021c121110340063eee98e03c626f608028c1d6c0082e1808209d41243202a01359c0168a13c140fb458558095c8c4360ae173700025a21d0f01354b7942027310c2d0ce31e21380853f77e00e20f158608eaa2d1900e56d75486700d72200c49e42a6099c55cf304a015ee7026e0d631c096c68e800444c46c50964878308e1431629011d445c320504f29da24a239eb2800a24fcc82075c551a08b4b389d0a347c2e801a924eaec0b45e5b2a08fc9992702134698f09c53098900429cbcf008ac7edf503f86920d02610785842841e0430173ee34a10cb43e635821229774002c21f0ae01580335e034d0d57c06689351cc0b6498e3005ecf6cf409bb8583f01a52aca380c49dc2ca052e68f1c09168720e824a20f4c82a3daf4be38f49155023fa63e9b86670ed36809d975d7a08a04723103a967cd401d6b067d80e5092d980421070a114794fc558066c1e5a0933c3d1ce196820d7304a04383a0a442610dc313d6591009a03f86301f060564863188e8740cc9de9b8099c41c831abe7aeac019ebbe1601281098dc20cd05d7c049845824814e3e64e410795cb2c0492fe148048a4a00b023f1167740f61a7164099c35c1b023e6d9300a4301c76809f5f9a22036d0413f04285f0350157b82854117d0935e074641abc03b76c4688106244c302bb5ed0b6082e68a4900a26d14982311bd75c0bf1ea06805eef4c9c0133175a7063ca4a4043188f337e033708c5c03b16be7a0433b8e9b4000611244138ae464d04c709c5d0054c2f0d406e9af506011044b4d049c3d66404afc154d4462192d6a173cdd48d003585856825103e60451c4b93982022cb2bc0ad77a08301ff31d1e00a29ed2aa13f4aaee508658349b81d734354c278dc2c9a085a9adb10b8a5731f00d1317ad833140682601269b31203360977686341ea66412f085118075c7ee7f043458c6d821aaaf49012b4b01a8032406b4204a40c8ae8602b0d02c2df56d44e148efd0f8127c7d66900a893fcf40fe501c680964544640afd23b7b80e2413108057a022ac07707168004b91844f8a5c07831c0ed4c551c006709026032875e02006cc1f2940b55e902803362ff3c01494bd8508683e6718315c24c04149cfe04300e619fa2065c8382740a91f0828031f05448018982066001b4104bc0971f0a580642e49490ca515295025492c344223e00ad800f213f4504801b8ce824a1b62f471c09db5a37484a29d02db758a586529600980aa5deaa007cac6c09044e50c0f8a3822831c0badccae007004feae049e2747700ed3fd38432c80009e188e9c50b0aab2a18005343e815c0e559330c041aec9d90b996b242805cc0c4342931f69000496f712d03865e0f601c3b534702fc98386619226e80b04ab1c01b815da67af004be080e801d881b1904155ae2081cfb4f1f02eb8a7512093a5882c03cd30134810121cbf046f6010ca226b028c004aa0da3a80b034d9e012a8048b618ac97462042c1e50c01fe8b3944aa01c13d0140c936eb01fd778db81413d13740da0edd2c194e14457033a59321024d928260070c11654233cef5d003966965284a4c08130299d7f4f80560dedcc046e096d180c0bdb614033d0961e0552dc9dd0c9d20018022525930c10f53f0d409020ed650440422b9064a93e0100076050d002aca5edd0bcf6220381b92089dc04a42165e06da81e79
private def patch63 := 0x17cf11cc9044663f50049b4e604815c8a933e05de82399028e94ac2861e2a8b9c0f82182e401b9394b002d28b318021204dd2014898018603dd3549405654aa578ac80bf47c1654651d40a1aca88d04824e561828da148a403ba6f1fe0ae4035b80c3e4678501eabd89100fa03d6c6049330cf004f8654a202cd85913c1608ada6e02ff34928033389efc023ebcd3f02dfe3a82c01b488fc405206020e009f4d939c6e90df6d009d4d3cda00129c42502c01c31601305ba266033ef670b046e7b06f8479205f1412a9cd9ca146b3184309e21ade8024839d59014982f4a206c51896d01c69987a01c5c287b400526ba1c218e4c3d804757aa418156ca545c15f8062bc096ee18f803f97e0ec05f9428464094e5e94a1aee5fd2a057e2968c00594db28815f8b69e815052d46a03b18aa2e0268b5a45c03226c16c049496f9a049925b718294a71674076a5f2701b045dc1e0d574906804b2be3bfc0745e06201b065647e041c8205702af06570436303c8ba0049358b6006998ea800262b0e7011dd97c7014f72893f13ac8986980e1995f041628480980a0a00671033789ae6803e435ac014bd569ba02f4cef6103b97154a065fb7623001d1fbddc179c4ff550d1e55ca001f4baa91000314b73c06e6a373d004c005e980ea3ecb7c2116659e617befcdca153c3bad88199b5cbd81245d10f01a64649ec0bbe8688684be82ff2c13191f4ca068cd72ec032b2d1c2814d4934e40b0d6d6a8098ad351c0d6829e99869c8418000a06530240abe7e02b0c4c71cef0185992e2048065b18401bd328a2082b1a3e706ae9f52605545131620a749f83803b07d30700d5bbdc1412d826d760a7c46dde0b358e64602aa8e7680225a5ea7c0af43d827099c9821e828e06e8c82122394761948de4ec028f932798642b7263c0bca3fa0418caf0c67056c1c693065238026055291b9260a62831960126511cb80481a4efc1208915ba08c0f1464006e934e88237819bcc14f4743b80aec268b20d562c8b282b59393ac02d65ca7a0aec034bf0cff5ee1501a5c0c8780cde02c72161f1599c049971204803b431a6814e92d9620152b378302fa187c88245231a780f620b2340a72998120acd87f0782b297e2d01169db21e00c13106700bd7379001fb3799445558d4222103721df90d290430300d394fee00fc9086280133072ae04e33192f02b297522c0cce350ce03c52c81f044208d8585e71b7cd435c42492c11d25cfbc0d25506678d3d49536c069e5a1340a265e20c001796896829d9d25b81360ed4a6143b2a02e08869800382a2a220a012646cd821a9681c0404d86307a018a8d1e102ec618082083e9d2d504b653112840bcbf11006ae1ecca09405aeaa04e660a5b82b505e2e014d92490809de3aa57052250e3982563454c8355085298071649759039c83cad06639799e03534c325603252419d01ce9428f82742e449026bdd160635eb14993055931a1785aac365d414ad2d14a09b0a6dd000d396a5880104b907812c45ed3e2a9269113030d8ca6f81c4c3a0f032b9723ae0a4c9a04205601e65500e1c8866420202377c087ef08b604d52ab318512c9b28c28aca9f4211cd2c0cd04b167a7786a21ed0340f4a0807a064f160dc08f996421029e9f430829f238ae80536f76950bd081c40027b19f8582c2e328e012cb2ac8b14211f7840643b7525811ed16d1a07ab02851047c5f305062eb884f806fded58a13c453ba4026e63b95017dc594bc142d4c89e0431191d40b872cfa480763c1ba8238925720096e9762508de8cf050110c923000634b2f4e1a7a43d6b03915f16c8293a064a8139cbcc5e0a528e40100237098b82711f1840039a2dc40046d1d57c0209908a885e902ecc415488f14006e70d49101245e5ad81cfc0f4e00f69395d212db2907604816ba93868da5f01001fa0ad2205eafd63f00aa00fda00324a047013a89cc5c082ef3cb80bde7b6b5022523eaa027da3239a078236b32053d37e20000449f4482ffdb84260a9e4741404da3b70c8235aea86c0c7964e2e14d115db3008894a56029a8f85b41205b48c21a984a84503962ed9c016c03ddf8139948ac20a5e4f96c03f17d029861e13ab881001ee0ec0722ec62504f91310a86a80122282d76179d617ccf9cd301186fb860161c662e8070c6af42039b2500f04846ba4405c9bd378454313486e09a2b352c03cd48b7981fa243b701015055c2027e477a50a9b5f990012248210402024f9540a6a6e05504095714c8224976b2813856115c0902d742704e756c5001b537d9d803ae3cb46193a8ca3f11c691c520d2545d63c02395e6c808b6e104703de74ce400c744d810347c4db4201632740c01478d4e1894438db1809a2389c8013125ce2040a79214061d0bdb7c0b755ce4a0a3a3959b08bc70980829293f5800a6e329b20a6c26d3004ee0ab0a0043493400117468d8201d511e1d11627c35401d8bff1c000024a1d2077abea9f01288dad7012d46252c14dc5621c17d4f390309918770e011dc790cc01064b134102005fa504e70730b828709e6ec11c13ac8c06e8f79c7051741c0201a140b62c04722f3aa1926c016a04e9442ca00c9bb9b0c1339442ea108adaf0b03af7f233829d0df1e46df1b94c004fa2177f024143bb3811ac387941139ae2a804710fdd002218ec55057d0e5d8804a0c5f2400d3165e4117f3cdc181c640729803b24715e03052244000b576b678013425930459a3ca8e03d11ad5205221fea584432cbd4c1444eea1607a4f804b0d350c26b028e90957408c23987407eed161902158b4be0537c67110088c6cf0e09aaa98d002d789a06856597cd802b0a290b800e91d1780d1b1b6b2025899e8d031f417d2602b0f9a8f011591405008147b4dc0b89a85820826e116704c35727d864c8c89b834d037850036f0e5f70028401c00246a857cc80461f41a15450d58101318c4cc0262aba2ec29123297212152148b052d1f40606112869e001f6421aa07f630af004336b2bb81f82e49ac00949af261a0685c0403c77b229868e98d0b8071e1d3c8041afae60046e67a5c82960c204c109dbc24e09aaa44990288315b2027da290b013c08d382233f1e08401ed50ba581634097500c992263408ae376a500963bbbf80a4b52c00323494ccc1968b447f02b0894118075c7d314310db6840083a3eacf0006882f8816ba4dcb40d86048221650ff98002558b25a01bb3fc23011b8f2cba09ec7bd1604fd228c389cc2ffa340cf600a92021c3578d0bfc2356f821734a5ec0c156a5d61984835ba01274f3ab81433be99403fa3d1120a142ad5d04300a1600015c198dc0d91f5a9809cc8153f018d7cb3780eb46b1403300b740017daebc47049e564af028f8ef0e014883b8c60a4403878018b8e40c064128976c14148c2a20864442b504fe22cb8092f03bdc002663528209ae9b47408638f628880c3d6a3c0b45dec7e048d16059040d7240801e43c600c1091394ce10cb07628042943543825b2b60e0126c4cc981878236af04cf4ea50828f0391b009da18ada09bc8154a000c85d0101b0bfd06c0aa11fe6407a8e4d6e11438e03502888b23d813c8982f206fa40b180b9c7b4018222b510240245eecf60a260c4dc02784519f01c32cca9811d835ce012366d37402e283e83808a46e2281001424e408fe951f1092071762062d9cd980029803f0c094a08a2e05011be98001c46740813d8cf1ea135ad7ed704a457c1902671616fc12d1491860604f71ca021a87ea50010c5a54c11ad8993001accfef604a3508a3810cc483f0073229202230a49b75022b85ebc028685328012186449607601aefa0060129c0846e46822c139cfc80e00502df800bb6561448611b405444b421192404f8ff1d71c630af3a045ec6720c0f210e57009649812c00988cc4b850db9fa1012c530a5a09b28688c050522a078627b1c4080f35d292e0892cd00f04dc4183201b3249b740b817659c1754cd61f03d965af9807ec396946fc0d756603750cd8a00c3892b6045c2eec600e4c9bdf009d07342e043e672318258a6a3a80799b8d6209ea29d2003ec3c7530223808a10114c03cf01110f027f04943a8f400249a9da40e81de04c18e6b5510047a4f6d080324583c00eed5ace205aeee607006b1e9ba81bcacda3c0881f4c1800507eb5b0b6e7a0658d70c1108833ec7805614c30c0b104fb17448827e07c1c81299349e8124715c19013878934815541f068ea1c6ae9405d30287a00d35bb8a85e039c20813e46489201c31114a04d127eb80a332ee2501025a3260090e865c302026915f05a5bde220661a2610402d70d56403a07467c05d9ba203c10793ac5405c4e1e370cb146283046d4415141308fd9f619d20591401ae842c900b7b9da1408460caf203342bf640cf21403f0489bff8100b21f52fa19329154e03cd68ad5826c9344ac053e0f35c08420269104ca008c7024a9ff680058a2395e099e565430caa49c5580e9c265685110d4c941002cbee200748a003027804a09c10e450cea0241110e704e724c14087dc2c600104d823160912a684b044160a5e05e38a3b2810e416ce6128eefa5804e71f23785e7afb8040a25fc2e218468823d00973f1a58159bc874412d0eca6010ab06db20bfe6867881d130786c12ad1415a069ced52d02613039a025121d438132ca822009687890104515cc0000b842654413202a2b600eb0e9030b4c2717a844a4354740fc848d4017dec896f044456cb306351c87ac093d9dd3013fd09c2a04bc33480004e03cd7c11acf53a61966489720ccc2ea198169123c700f85ad0360386fd9c0044f5b40a0103c1a3f411656293817e4d205d12cf7cc85849cbb49300b89bfc1e01850a540033777a7a859cba05cc4cc5e500602150e44804126287e01b6b8857c0679f33d0085079e320c651070f815fb7989c0cd5e210a0800422840a887c4ba8043084d6810218229a0910918f3046405f0f041a8f2d5c11600445c128f0c86a012c85878826781936c07bc72e8819964cc6104934645f05c329b9ac0cc5d529429a21d8a21137357a1023020c6f81314b084809745bcea000785c7a01db2439c00f314646a039ee764504246022801cbb595cc12dcba9c20624da9f6013c85a20093eb589701288ed9a40892b1029018f33f9c025c97f04012183c39a197e52c41047149492811140f14c0d95c227a037a7cb2600ce8565408a6be278011b0feb200958690b804414d6c804edc064e403b855e9c02bb06515037b7182f023e23440012c48ca32013d0a87f0cc00b66890d1b949200651fbb1c03f4b56d0044d2d502802041a4b424241369607ce78e5804a3208a984df403504041612114079e22e98029a7b4930078bbd87c0f0da78f00838bcc1603996e21a01ba37f3b800ae1405a097a2e09d049e24aa881f01389f82275aed1c072ea6643037a21f6202138a291810617a06421ad0592000d98229e825517b2940abd3d592383cb78d80a2e34f8d01ba05eb2c129c8ea28041501c050b883874f80213fb64c127cbaa0202b2f2df004543d2d809ee9f693c1238c0290067ae8439022f7cca401463dd3c00b09e0264180abccd7042c5940c023e0e96a80aa5ee01c03670309e0b644d33b865b8590f80539ebb9c18c4285e20aad50d5d852730ba340a59ed16e09563e8aa02717ba7d825690a0a40d7dc20e6187623e19010e82a4684611c8ca4024a091d6039f01838033672276824d8814f00cb1c229006f8dbc6409461f79b80e9c040cc0981305b42322fd54604812a2b281813826240a4ded0a80810b510302414c56f0010ae8b3006a9f7a9a0844b0889025074ee400d140620c07c9f723001ad05030020c06f9301c03642700029d045409560e46304aa1540702550970340509f0b2c00e304840084178af401ea1bf9381264a70f802c1004dc08c881855818eb9434c037a029e207e034a5800c38184f00512f7aec129825042022e7ab1710741d39a81eaa94748293ccde0207acc14e202b91537c8480240c040ee893cf20258fb159049f0724f894f866bfc0f797b1c004ca756ef08946833f819238c26c1258641840194f99710aa4712d381393d20ac51d4d59f007ca7222b00b16f322003bb7a91011352803000a0e7616
private def patch67 := 0x68a700bc08a2b7ebf0493786768270977aac00fc2a7cc16caf2aab059a0d46d025eab09a414e94c2d21b265a825051163e67858646d76009f2423fa0aaea300d01d19b04801cc4693484c664e0440a546163c03db4c79a0674b1e67009c647bbe09f0c318b03cd8a4390013ce427815095e8080a0cccc5c132a8950581cb4663700c3e41ae8057f29d15047e78c8e82b084978055e8ec996073625b7e00b07bd8a828b28776c069e5936a1211368e9000e9c4178075ce008406526b91402d53687b036163f8d804548d8dc038101f8c0ada854a805791e8b7015dc4294c54e0be4261b223e00f0c3f8080402c199021c15e0e793c03e933038008f9b84f80aa017f60153d2127e0ad07912600bf9b8138632b5d8a4162c868e01b1e054920bb3495a081bd99bdd0163c438aa043520e060acb8daf101b0c5f58c0156474502b1e1885d010e9969c82c11024180fd951e0603fd31c55042b8141c002c0c8f601315bc0601041350eb04f34e50d019b48311c15508c39c0387241f7022c67fa8066093fae016286507a1b0609d060b538ea5602ac0da720062a6782c06d4f767202d84d1bd01fb0c0d2c32a804dac034cb4b8711ca249e382c40bc0240e5e299ba00f332d1f03548dc73027cb2306c29320256c03d330891042c5c55c04cc934f205410b8cac03c51e21c05722f478816fc8c46807e6600c6091208aed150957cbc88f2c4e99c14794a2cc0986b82010d5c42e358220bdf4300161f9dd801e2cff5f04e95e4c189b11aedb807625926e0a3c9b59013bd8648a020eb449d8142d7790a0944e04f201779846982be8702c42825e05f006c24437904486fefe01e53cc890102d97d2800553052d03d93379f82ba0df3e010adfb09c09c6c4d3402b392083818a23bda805221c5200928316d60846958cb82bc8642d81518b035e048e0dfb5047d54340008ccbc47415e8108d40535254ef03aa858a3010b4af2ec15351015e0175295a700cf7ff6a04c2cbf1a0100e0583a0a2c67e0b0070940da02a6a0637014a501b4e094cdbcdc054a05cdb805548d7b01135e80e805cce66d600d92d7df855219be540059886d409ba6c660041c52769099f45c464043a4fb42078ef0e1d0b568b267828f0928640d522f05c1ad82f0d101d896413829aa6019c0d422f09a0812bc2ad0109157e189a74405f00cc5ffc6e0a12a794202bc9122a051b49e37013e56028607a10490d09d65c5b302b40593400e4493eae02a2f5ae42a9f91a2b0235b427ac14e9129ae00912f05903cc18da102ac14e428077654960273e8733101f292aac8086bd6b980349b466a1a6e1d9c80a899202b05d1b77a1805cd117383abc5a404055f0ae8a860c3e532414a11b26c03e4223b1016b8c90f017f4702081544662a618b8d2dec1d18286fa84314b721410cd97c8a0ac0160ea00bd1a7de0593bfa8c84c01bf59e16810160b01b26879c00464b610406225681417ec64316151c4f21f0665a897b404aa5803c16491550002b2892e9826f1d68bc15547f9f8172f0aca60389838ac867780591c3078e75e409fca394005600882402ac91b1dc74f010b26031b1422d0522202e98d10024e9443be3f39e022117a1d04dc06d2e821cb2b8bc1469281fc09329ee3f00457a76e00fa1a0e68330d42be40928d7c8a005095c318a6e27b704353c829ee01532acab05324065f0591c570000b51a85e0196c4fa7b001d954580941305cb014f4b123229b49cdb801818fec986a49561c00245f856a0960af9ca035a0abad806a4a427013f94d89a064677353054a17876017ec523fc35483304a08f2d59360d051aafd01e90b9c9c0651f355a03f11b99a093a83f37813347f070151c8f17009bc5662e02b67ed2684a285dea805b8f5f2236d4eee3303eb796ae815646e17803122844009f27adbf026e8ec6f84524a20f0152857166275ae024602206878a01ef213bd40bd55b6483a763352c03737bef2827c28c2bc0fd9ed8de0980b495900ae7df5484a5237e08090a3d1ba0a8e11cb502188e8a4017342670c124da10e40a423599600aa3f7c804b1396bbc02d23738c5a724190304954b3180028ba8ba0148880b06059716cbd09749128c01cb40f20c0cfa1a16c0a1c9100c04802194e80ff363bf450c5d20d006ba91f1c00de7a15f86249d0ac014c821a7c075208f2f01fb16fca009fc8f354039a4b8380894cb5d7032687a0c02961ac0983308084a407330244014de5565b82049c0b7c0f1df591a0a4449555053e15a1b00f5385b88113c0358c09941f23e016f9163681e13c36208e09685a20009240c000359244601dc3f20ec34a455a7c04191995702f188a5c0275a7e2e80dc1625bc0092a6f6300fb9185e825d05e9442d3d05e4c139320402045d4d52b01de3c65ec34e4240880a1c2d99f08197836100aa91ce54042a36b180884a3a5d00f575967847fc8539c2a5c72ee6082804ae804fa4369002778b87a01418c92de00b698f6d0cd11f30d827a840770248e4408e1738acac70482666240638b35444332cd2bfe0a2271ce70d330181302082ab9d832fd1cb8a2820e84bb0bce65d26012e1fad7c13f84d36c007d21c940513024b881d83cd548206638ac40a0e145980c3f3c94c023da8e8003284f144c22c71f48804f644e69049244b754024e10c7009d49781508dc85f0d80f1c720b40e5dc9bfa1776f740201958f238021490db2032258d0f404e2bff07085d8fa78828c19512814a04e13a12311f4b50b0685c5081b8b9c84433f82034c46c0da65e04dc1d8f8058abaa90812c56b87e18788ee77032674520821f282948095908eac191e3066905081c4b8821111fb2013693a91e39769998300fa7136d058dc2515c52617e058142215f7e00dd8fc2104aa45f5c42ab8dc6a202691d8cb00cc0e5c8029184729414585d23c068b0480b01197ed3302748037302da97256a084e95e75050a35a2d80c34701e407398de12078eef8e804c751856817130eb501205878f61908c287e1a9e71b458204a23a7c0cae091940a323c89f0c6e64a51027f0a05e4342cbe178032254b7c051e0ce3a060bb851dc14584b9d6031d1714204835e08e007747611c00bdf14f813f517cab04a25ae2709241b9d74145c7993a06350016000448a6cd0030c377ac4b42198dc09cc5c19101dd037be017784bd340c71becb80392e6eab0d100d28200e7c534f4289e2c0480894ab60700198370f82049fba8c049dcfd6a0a1c2d8f7035b796ce826496375c08b9f7c523464cbee509894d3a5822f32f0d0a98a1f22017e4e48da047a60a43801842c7d440f026f0c2820bf6010466317310619898aa80591d2d4c19e27847c0276846bd8a3631425432e51c2de01bb1b07314243354e0186b729880cf9ecb10174af287204636345b00afad4c980192368c805c701d6502e284249820494baec3184754ee04bec42e701d78b04c027384f65431b18806a09bc870400b7c7969982870511b8111994a200966a00d400aa6178802868400f013211623609d87682c04c54609200219d2da80934396c449965a9ac0c49554f581ef39b014107db107802840577a013b836fa04fb43c5340d316556a0a0c0dcbc03537b89581ad3b569c320d552b405fcb42d21a857ece9053243b050016e3191a29d0660f9011114bbc0201a679940f39ca9e0026916c8a049456c3780abc572d408162313832d07275e03280919401ba3cd3980f706a5a402591115909048b825862532308813e87514a29f2280d401f388e02826c1325ac01622e89004a90d83702af78505847045a1f031613a3ca194a0e20208c609dba8184af7ab01370c8a2c07160dafc04e412aaa000a882dd41388d791001a116458001081b0009cd209b1c01c1f4480156acc6a304b3224e88113185d3811993e37009ce55cd5000e85ed2017627dbb00fdc6bd6a09565bdc512e75f35901f9903ad009ddebbea09ea320080a8a01da401013e184807ce11ada1638f7d2f0b2b71cfb827381047c21f225a06077cb72400c3b6422481608a5ce030598cad609860bda50499326e9810a437060027a2904209e40746d03fc6a8778256a5208c12bd2602a093498d0002ee61f4c8177303a841324e99be061cfbca40c1b3db310606b4b1a00d81d12f8155efe1550b45011868a700a44405368bf93012b90ad6c0039804fc8195bdf29430dd861cc0626b82a11151077b20c34067da4011990dcc39c81f0df0c0b6825c841142e5d812653590e05b0ff87f00317e5090141305af4408a211fc20ab0d156023b4e78682730b0224123cb23bc09986a0ac03427a21181f8b2f59c13788c13c35c6f6963001e127b28a522440503195589fe098a664f0011e25fad02358428ac27f1e9c0e099442d30003688061826f0b726802521ba30005eb0b0c040e660598045c43034052ddfc8a08b4a8d460a1c820a201f833c47c12e488ae004470888204b240a32008d1b5d2c3358771a807bec3db502951fd9800c6b50ab409720b8800744c85ef0bf956afc8038b42b100d7067de4091e9905e12bc7d49604f1310b2c4561c8cea0247015c0023a8109d85ac3b90cc0b8c2de3a29129a858030c788a081eca8b8dc06361811200a28cb33043a5e8010187bd91200205e64640548ff48403d96b63389d1837b300d19ca2f8087262e37010981ccc018a3c04a8241a161fe02527d73803f454efc02312983ac133c4997a19964c4010b247649e80ab41f4bc0e2ce3568034d0415412e97ba5000442c2bf44f9110cac1770da49b1428572ba801fc302f02abdf88a21650bfa5c00ae824bd05f3b4102431504344814a6e9e0604c21b06f81bdb9210402580bea61724e08420474108f7804d42b31803e6168900452dce5703f43d52986439f84e800fa12a00017d0b4360128828a4026485b0ac0eb41b56c048301c0303f163e778d98209b182e3420d8e0536f9ce5019c8384f01b52879d8240e1296438b0a6c7503f32773a05f32fa5e8106c99c9a170cb62270349680f5826183709412ec171c4175c3faa901ea5a96801f03341400d74da57c09506800c01698267f804c8f2d1c0afdc7baa097a2185c03723ed50024097e60012d8858d60708aea3402916c516843ba2ac740c7dd023209380d16201057fabc01ecb301542b2d28d94170add43a0032261a005ff30815c2e41b600c123699f0609e155b6d01a7393164127ca79ea09501651003d92e13682441f50e811e0cfad8093667c14000f8305c01ce114a8c12c85a808054237f0b04281a717008fc0c3f40c4862dd20205038f4105c67d4c05a0105b4c0961e62c63010f1df102013bf86020d2915a40e5997ac617bcbcd46047d4041684cd40333c0f65899b60324ed5f10950435878228a6f0dc0d9d2dcda08d208dbf03211f96d007ec1019409ece65ea0482c5e7b046e280c882550120180a39eb07815c0e05a101123a78f022128506831c10219207fc885f8182881c5b01e23174200349cec4a171a106a701ce7de88804bbf7554af814839606b244abc002072b19064d94116405620295409186589a027e7a46481243de36c101d6e05e05d2c2e3b004e81e1880aeba083c10553032e0924588a6028c7a04402262660ac124c959ba088a049f2022270305817b37266c2b1dc0b5209242d511049b22823019333974001bde3ba806b6d017d013b0519801463b1550261dff02a07a0aa5b8041a56a05816b05fbbc32086828e29303908801727fa2d02170588200489dcbb81032c46a2
private def patch71 := 0x2fe793cd03f488817065439f504021a7505615292918a04d27084e0ac916727c0400e0fa80624e3b00054856e1506bca130541548a1bfa10ed33986004c9a6b60269b6e478360cec04c04672d17f01ad972d605a2c8b2c40be1a665c137b299e50a197818a81a44843ec5650970ea088103030051164215826a919aec0de6389e60918d321b00299bc7f027d9cb9c00da977e64154d2d877007e9bc7a02b123642c0ac99569c03f9006e002b29663a8210c153f45169f3a1a2974d8191037581f1c12b01097341201da2a60b1c504410d474caa700b3cda1b005ba553b406e31d8420b8d01fc080f6c38a7c159cba3240159374a8043e71b1380f84c348009511ef4407acaff0e04516fb10806149f810161092a041ae27f0300c2182c13809d4d9040270a6618807af0d11f1bbe4bf9b81e9187d54147d0d3fe2ae07d45603281dfcc00c2c22b0036247597403cd3286203f785a23801c077f6830dccfe3802bcfaaf903e886a22015cc9159c0352364c80216333d6050515d3a04b6cd02f02b4dd05e6053b2a8b30002911180249831bb414a5688060a4c7b9fd04945374300344d81b80aca5381a12f13402f00cd2fbe684f44a26b0145c40caa0440f6aeb01e99070406801dc91415d8ce93216931e42e05520eeea8ab59455500a3dac65a1780df698053d4f27602989d977015c4bd1f40a142426101aa98e458147ca816c360c0a95c0ae24b5290d821d2050a500dbb54202e5fab8003f2a1c301e07c97281dd42061c097e393ec1866d9e421a0870d9300994b75b45590373121a18bc8980556458360279b0d43c11c5cd2f20185076c003039122202b41ba32413d0524f016c8ee291009999e1402a4a5803013a16eb4c03e8a9f860cc029d54026033d5b055f8730940603208e6019498a0900744c93300799f4db60a9c8fc60249d668ec01a94692b8152520190054e6e399053d46aa2024d898b50146956a3c19747b28b01008953e8433041f383538d5ae607f4a26f601f21bfde854fc914800f914660203570c68d046b6830a0093cc61c021a4dff7a0350157c4043c7c84301ccc1a6c408e24bad00ab4794a802027198c0189c71434001e543360270593bf185c9847100e6451940085e5696e357d24450054647a2a81354a21e82b2e2fb8407a507cf503916c55b0460c9674c2b44ccf1c1aa66993b02808dae600493c2c1c3415728ec054f244cd0396830d5826ab3905c11bdd90ac03a92b90202418911e8008a24eac06ce52ab80882e29db04c269e4c891e176ea0136d941560ada3b0ce047e3f75b06243737c41544e91f0034d2c10004516eaee81bf37ea902729a4e7e098ad20240d6f1b03001724810680dd6241c81574a875b18d70b9e2003d0b0f10074d5a6ee0a947fc92011a96c72041b4bd1d81568d005802af2a13b02d38fe4802a12152400ce5ffc5006f510cbc036d892598157c8901004ee14518043e5e7a404ac6a07b01db0cad2c03925d02006c4ea28009d394e6e015f919e440f4a07200028409bbd054a26cb2868911184411d5235300052edb02054a232b3028519b7fc04565a9021646f4a6f05124f891001bcb81642d91febf6033d27543050855867007b46d8440871766a614312786a05550b89b01a84501a805da549b81a2043608045a70ab70650b5e060094e471b804e7220dc04051d58d80aeca932c14793513211d010fb905480dab3017a4267d810615dd500aa838d0604a056d0881b0b18b8c13cd6910c2a8c3695f0cee2451d02a11a241c138cea444061c9c74403c35796f028d23350815781488202bb2a4630237331ca067ca795b80bda34088041708a5e0229451c08531c7854013cd48aba03248439305591da2880969a2e98633649302227f294d404fe5642b02262b99c84fbd7dd341a6683062014094c51829323e09c151c9123c042c35ba000198b11380c4c6c77824f8d5f4401088339904ed3faf68a74ace2f8037c6cf62082c3eb05002c7d75f04dec9c0c001e588e9e10131fdbd008b8513980d6c944289500d78cc01e82b7b00d104e42d88f9c950d02ab62337222021b3b0010e4bdc2023b2eb8201395422fe0271288700ca764c8605789a0da403a82ff5e041523898052138cad023533b6b061525303e0701098930334225b08042ca516414048a3f411e127ccc051703cea00e2c855100e158758815ad11d7a01877337882348d1b0c3540058265a0a1f1fa034288008899cc2e53849de3d02a0584deeca0d4a04c670a45aa386801f64a26205af0b5c7045668ada869608a6080f11785581920d2c3f0537334498144c0e8d01128a1d9e065d0fcc601826339c029d18a018124d942660a765e47102f68948982023c838814b818ae21634e369108109365b81aeae0ba004864b180069e5ab4a05111eade821da2ca98118803d821462aff450d27056be027c8d17dc1500621720878b8a41040a7864601ac42b1a04a6a340e000732647c19615dda3817b3d19301219593fc0603005f301db6f37885e23c9624339d5301e02bcce32401348f2bd02970f84d413f935094089400ecf00df92c2402353077302640e17140a7e3104914f545caf019d42647c14b89ca0a0a526d415040a7589102861fe46c23ce4520c05cd138790cb93471a80e10e6e500dc873e7a015c163a10bcd50165019c2ffb6812956cace01b30c63303f663525025b2f21382b35a05b20984b6c71009d8d2d5827c9f15ac06a10eee8036520803036557572095dc42500121cec4ba153b0dd910957421bd02622c92a83444fc01c05ae387650b1286e0300e78d1e340a3e2920c0872e145d01e93cbba052e4660600f2d994a00674e8646053204c408113c6e17813fc8135c0820ea00e09fa80b22804547358c00ce4500a05542db6d00f990e140603ba92c010a593bd0041b13594040e56b37827a1396e80dc9b3cba0868df8c504fe11ad981f73b43c012a83fca6052d07dc800f36079800214774e403b6420a4087cde01103927e45e808a40c9540dc8db6380258f4a9c01458baca829192e23011616a3e819fe7d8e101c370d68028d183108123562b2206844bf3903b47b84781c03f92580fa9c034610172082d00465a3a1007547f1bc14946d02a03cd1a4cb04db0bcfa022bb4d2ec015e0a48434d513ce80ad17891e0004c7d21033147b4180a440b8800d0637658846c9e8dd8024630ae616e085eff01b78da078461c7a0380092312d819449f19b05122e61a01c3207be007f846ef61a3e0388804d645aa20177c2833c0e209ee2806170117104426ba230146c442ec0e44e45fa083cdf8690bba700e704f940c850145c8881a03691a42803f631166814313bd780cfa058e026c4b72b5051b0684182750676c813d06c314053f0d1170c7e30928810cb8faa030157fc322a342285e01e751b9d81491b9d38049d56e7e190cbd8c3090b7216281bf298b140e186d62a01170363703e466502026f15e6942b15a35620a2e2c45d0a500f7b5822baba78813f8c09ea095693597150e27037803cb11c5c12885b46609ee6d0e301330dbc1827e9823c02f55c9aa21904ba5010cf72a49f81ada0dbfc12117c830098a0fdf8031a54b7401950f7ccc092182dec47b6c721f046e552de80cb130dd80e7ca55fa0a0a5a02503fe0df6800b43c4a0c12755a1ea29f8630b50cff3163102739ed35c303dbd8c425f506c3403bd5534601a83c06c8a255b3dbc35f4ec61c02b086232065194285412ed42082054f0b4d701ff69b69801416bde02978006c40a0c11cf8005c880d70148360a8814248704c043cf2a5504f01a2b20a5d1e669021921eb6600cd1a4730bee62901856223cc784ea0ce5d009ce7b47f02584499d821799aa2c12d01940a030888354001c8c4748032372b440a143deb056fcbbe840cbd44aab06728bf610088e2491209901c9d8050b0501d80bf4593280fa9c39ce0a141cc2b008a8c65d8622ae16b82be1f9aea098c455ca14625a6be027c96d244014225ae404371283402570ddaf00294406680d9974d260962a14750cfc0e487064aa924e802d1ae5b60a040ccca0c854f8c90a1c23891813a8d796403e4e9e7d03fa5bb0f02779494100c7db54940260d66d400eb65b7981f63704981129872300344a9b2504a54d09288e842b6240c198d5340924ac87a00c1882b9849143862412395d07e07d6466c113a46dae08189af1ab468a8aa6aa04ad0d45a02424459980a8b2dba40c3cc463803b037764046617d2b85c68abbe411751c40614a308d340b7c0db8080e924dcd80319d451a06e6da5f9001f3b1ae865a20e5302db9e39ce08727165d03c70936c811143a1d82d25deaec168af4d2100978b01680334494bc057d7660c09d01ed2a041f26947867493637027c1c052619786758414076be1d021d2e56200ad5e9bb005aeeb6070cba47c11065524e3c424de249e001a7049e60021856d400dfc45170133cc4a7205ae3e33104f403a410183bf908420090c69a158ee4235008388c910c5845123c23b91169009d04d09404e729a118c84a8cca848fd1365203eaf7614031f49b71802a452090215218b0801326a75c049b49496844cc5006c100cf4cf20820d189f02523f79682402ae0f805062487819dc15c3f01ed8701b8152403490109d9684e00029973504e621243890241e52c0350426d006f88bebc09d48740f8643a1368833b02f83009d21681904ba04ccf820ab3915c279ce6e7c0866ae1a902418425382311eb7e4129d119e004c305cc8043c6083b00e4af1b9c0905d0c7e07aa7aa8f03c05093082651b01500dc5da0b2127ca9b1300907a91b82708182ac12884bb9402085bf56035b7529c814ac0a28806f59359007dcc39a304d52b211826b05c4182889d5c6c0804cccf102a76db2781633fa1e403a5016800398a8b05043325b2d80e12f0b8c052d80dca035f0c81004d80c06c0015c2856c28ecfde441860c1c1b0cdd05e28823aa9918c13607d06a081ebc57d015f55584814040a2140ec5853e6101c9cf23019a56380057fbaf67001196edf4199c5581902728183d026a8f81ac0ac0bd6360656f34070bc113f5d00894371e80149eec2c15e8f5d001b0c7ac4f81ec35433452013b87409882e12a01957a1080d553c86942bf5ed91202deeb6470248477850233a92380082831e860100eda4904c71c876818c3a460c05de1689807d447e8f04ad3a25e01b633c7b411ad1531206f2e44e7134920b76062a2765a009a9a7cde079cd647402184178d023e1de63c040e141e607bcd04cd04215fa48821225b79000a5aa54a10fb0c46804c60a66f008640268412351c09e17d2cf02209895a7728911c0c2b853180e97e00c30b49900df79b09819c290a480d9d9cbc2198a1c0af037857d2708b24250b412cc61a6029540895f02b24c16c84ff3f6584050835e940908765580421582a982252ab30c12387bb401016f81ec00d61d1a501c233e6a80f213b46601b30a05109726ed3702618111f4086d0d6184194f61f5041b5c47f01eb33c2900aa4a561e15e839f0004a833e4c042bc203cc0eed5143c01db074f401696056301a8b84508018e12174198413412045c1790088361c0cd812cc9e13c06d4e18d3035d3bb5a000ac0c578307d58ac0082c06a590cba1f804824e0ff5701094ea42209742f49e00eb7c2ea8161ab4a9c0e19b520e083a0aa4f033a74c01801c8a3d200ea548c66048c4d721038f58d1101d1acd81c0e8d86b6e08fa89c58047b0d2dc806301dd140820e0630034ec6aa709218360d015fbd12b40ee1a50ae10790056c04af06873825613e10c67215f5aa07f4c10a40b43599280228a8127c0c88c45ac0896a482604680a8ec840141d13c12a8379f608145424403256f0c18153bd904406c853e68012ef89be02fd734aa81db0a0a600eb9a09d2055ef44b401896953f81d7aa98242f1d9b032084cb147104ad1d82702498ed52c030d8e55c2274e7a2a091080c8f02172914900e80b9d201232d627801bd67b3e84de3e95702fed6926e062c8b2ac13ad6863106459c100006ca010ee17bc3166e02477d20484b740629c0a98b4dee15d0dd5b0031272686819cb8c23808a5f680206dc78290094980471853b3219785250a11ac10670405501938024285143e23dc31413100a03b6d6a52035b6f018856d12cbac2b49dd0a40774a81eb02f475828820b2c5050108cb4c080686db52303d93db1880322b8b600408606620452f947d0c464c05281bb35e19c0df9ac0da079a816310abf77631024307950c0741d23c812d0ffc642a1c6094201a8ac38a01240a50120642e28ab
private def patch75 := 0x15f45b3380b16688cd055f056fd82313f81b405ae51c18122e417e10cc35c71f01b6c4f73411d5f386a09565eedf048d716e280dc01cf7004e62b538074714d6302026e1a708e3b8cd100b21866b415272a957042e2279e02c41ac1c4166c380da0aea7711f03fb7f4ec068baab6f805fe6e14202e7378621b41906890506b22db803dd8df06014654fdb10b06cbb180d0455a28154d31a36024a6b3d10b7c6079089ceac7cb009ea5f06e21b8b5b9a01e7527cf86c11863dc144875ce009d84aa9c05951be2a82811889c80309fa60411930c6c5005f8ed33000ece2070087261220124851fd704cf656dd82bb1f70240e02349e404fb29d5d050b0673d8249ace9e015354785a041714e7303e587e2280a04918886a365b88400cd3803905385448f81e0416758488c9a78c19ba8d66b0c0182ea80265948ae010e49065a0817080dc09489b21a81154c50500b6616cc004d91edfa019198c9b0297a9b52c0de63517c0a16c4c6b0037081ed8078c23b2410858dd522b1e1b40009836d3a7829d2ae050058e61aa6089ee71e904ff5c6c3800d4cc4f8053661aa80a52b4c01038189eb201b538eb140fa8046aa13da977a203ba56b8c80a34c252c0e063016805b85d39d0c717924482a7859780014807fac071606f770c5c011880040cd3210069c21f981218443cf0493716a3888385df4813817e33a02ac6bfc102df92a3c0018c6b96412ac9558c18f0e299a01544b5d38135c9360c0f2198d940ad63ad5f009d99c60018d918e40157c59b2e04be46fb30ce36703f8291a406bc336d9f17e18e2536ef00dc99a2a02313717a41278405a6115102ad10012970b4822f3b254c0e7479eca01512f93a047b03777808eb02dcc088e11d161852d764b05484825501c54454740b464794207490d92d052f4e08e81594980f412a9ba99a15ab1fd401482708b1818347f2942985b0e4a021f1ca320529416d882483626442af19166414aa363b10d7327a06825bb266707481193500ae60bcec02a97656c85dc943d4031edce208097cb020c0c3e7b07106a80e56741594d00d2010d1fe1400566dba0004ecc60500735d56100aee0ec6305770d61988fa34bcf413c974a62078229f51036589892824110ab6446825c14215fecb7140cbb5f8e306ba8540482c1a17c0c0aaa3158003a84d99082b781c364479634c24035ce0f22036d81ef680bdcbb03c33997ea440ad45343904d14432401b3b7bacc158446a8014bb27c60025e93e11828e8ab8542dc5cd51e0ab270c5104f91e127829b2522b435787ca641ae01ac680cd531d35859e311c200d1629252045cdfb100d155545682af18722c358c3fa3005ae56f8b00e89668a01eb4104080c701570602c908e9204eb5f85a8239005b88109d85cf604e325c010a5a8dce0028aa5c5ac47be5507008c4066ed048e6c8a3028f9ef6b0061e5980e0ad03a03004057e46e811b89cea809ad11f060822f7d24153946e1701a1c5b09c0b2d15ede08d8c3624016e9605c800db71cc0068a25c8c07130f06f056907817824699fab41241b12620572bc337111d70d8f0412cb90e80d35965d20a760cdb3002a1abde82ae94c1740eda0926a0854e3dce005e96e3902b0093378023235c3414252803b0060938c0827808293410a16752e08426faf800d069f9e05d64203440579e15d206ba2536603ab84a0c0247b7211c26b4bb75009fcb0c0f01427897404c5caa01c235a590480a6e01dac04e35c87b00e64895f00edceee500894446eb0b8860b6d80f0c6a7780a0a4295e37170c46c055924e14809f4a246824e25516202d23afb1001c8e2fe029f14657c41ce569800ab0138e20cc5510f7820cbda000088d05f0e0ab22eca1034989618824e3542a8043e558e6013f2b4880d5b0523b86a318e32c07e9f8540072cf1e1104587402302aa08038800f57beba09c822a4901e17f54b01b6aeabb807f85df4602ec5efa400697457f8889a0fe58106de599e0a12a382204e642cf602a197938029124588e04e2b0349010c2d7d4021a3a64bc051a492a2042f22ceb099c7fd4c01b7a9bc300bbe3189e0169290d5013c94831066412398013d0f1bc40429228ed01d59266e8641b691bc10bdde0340864ee43901ff8810d84a3c289943540489560a2e7ed5b04dc42afb0253a5d8a014c8f20101aa0158800d510400002302f586003964d9fa018f28c2709f3813390151391b1011c57141e0954ca8a213937f8b982a685b294145cf1abe0a587d45402b58aab001543afa9813f81741009e43661902e684ce88225b9b05c055e4d91601212884401f054fae028a14a6d455341b8d806fca4eff0c756c86c00f0c4f7c413f91dab604e91dc1000de3cfc9802abcbb3434113610408cad098b03076577180c346373401aa4f076021f26c33022512fca004549d0e414c4d90421072b775702c28bc588122c6c4e414a80aae804f81bb8601919186c84030d3e98062a48864089011ed40a0d7d342825e2fe0f80e6e0601602ac92f7909b68e2bd0100afccc84ad221afa09b60ee2f012a6199e051a46f4703498df17401c122d1e0add7f30d009449408013e936928063c99f270d3428462869c0993e40752430c408d6c899d049606d4386899ea44809ce31a181628ff9e204ff4807d869c13101413256d8a200852154304576e65b82592b961000924a0fe06a8a0b0803a31819581d987cc94010922ef608ead4c7d0511360a78000aebd240e7d525ac0a6c1b0da05134102c0a9203756401ee488e0000f16ddb03d46cd0d802ac8b3b40c061f96207d6e2dbf043e5e10e8191c0c66c349452a8e08f8ccd0a1388665460042c4b7f40c7e1b0280878c220402f662572805bc3988014dc2a8f013b0b373f006691c3002439769d0334494c3219ae6d5e90530220430201a7ba7c139d21a8e07eec8e37037e7f48f028d18e3e40e89fa8d60079218ea0c296fa9b8214829b6014cc460ae094046e5e0a55892be8485c0998c347cbd19403451f86d048c564e4018a2e6bac0eedf18f6134ec3b24000a91241096f3bc95c47c9b3dd0070ae421f00de9007b8685879648216235314287458ab8052420c73829195322c0e984363a063cebe3f0cb350ac8805c1c7e100fddd1a4e00406578a0a4d09dbd849c4645e80e21fc1100988741ea04e44be600e911420940cc9655ca00fc9af63031273d2a017941e574267183e4209e807dc201ff866eb81c2972c683055b032c0568ff1f803276c542824e2fa044296d2469223da30b8103e3714c80522c3f60008fa232ce10d71e8e103d07806e0a149f2a702a99aa580151b124d400788fc3501ab4053404d920203e005a8777003947d41c82918431ac4192024ae06e2ff03b006a349c002618c084c14883a856074cd9a1904d5346de82900af13034804c88e0a3a3ac3504e5018e681a438a8e0112988b36028f1c89f0067377bd80ff3f38fc0f41df87804c107dbe0ba5770b6863132f3482694acef400f7125c003a27aa6b824822f7f04a7d9f592027d1cc43033633d94001590be1c142022a800a180d52600d644db280d4463350070e3192603b2eaa98048410f300007ae7cb00da9e72fa06e6f29760afd82a838659aa905c054dc1592097e751be04ac5663d041541b86807862f05007b22dee90cee3429982739625e813090431604465036702fb1f79f81253ae9c412b9530be01790f1c0043f5470785b13f007410754149e00861cf831b7779e9d0229b085600d29fd05a05d49870c003a131c101f42cd9400ba20e15e1480bc6fc0aea6355b02500088a814287e8123764e6d6704fe2e62385b0be13e8634a18ba008ceac9ac049f506a3840ac058bc1370a3312094c3061803fc7082b84f44540dc13c4262c20638f699d09c381afd018d138cb00d114bda43774ed07602ea8322e054aa40c9802662ea00145511c7500315bf90817ac102bc06f22a12203f710d0c039112f8080e1025dbc27b892eca07d2e301101d186ab8026d0d564406f6251fc05feef1ed032521f92849cb74b003378ee1720826bf1d50409654cf05fe30b790086546e40018eb4f1f03ed7043984802dac680afdf337818ca2965f23874e959816b4132a412dc35bc62285065df047b480e784b445513010387055608e0a798303707a43b827a9012e032fcf4aa6992e611f404df38c3f01aaa6bb344af90863809f803c78043610d4480278bbdcc0c1dadcb601d63ef6f0c7957688011543a17407322406809688514201728888c067788a4082d39ef0de0504a96fb01ac8886e05832e5ac802da2919a052b0412f048e432d80007c533300bd5c9c3a15cc932fd03f76d641856abec5d80679d7cde06d0ed15004c3256cb820435c07c061e19abe09c2618a401718925c016e2f2ae01039a812a148292322029d6235c00e03f27fc216e28944027f12ca302be6275582679e30fc06d8216c4095c8ece202538561780a52f1bfc117d3ab7014b83ef4904d10c0ba02671e212807c169df8175ae7c2004895443780ea8b3d7433c447820187abe534046a5b036000b13dd980afde03ce04830ac8903de64edd841ec187281174e843610d913c340c062ed470253a570b02138c76ba09c8040f808ac227b286649c13680592201a400c80936a04050ab5000b02b2c4c051e1aa70063819f18048f50e160220ac061013908584002fb0ecd4042964441866602759401156ce10075edf92004a548646827308b1d42526208e82674df9e40c3b6140102409307fc130c8dabe07f42fa9f116b87c35066918a150064c986aa2658dcdff02fe7ca6f02710a42281128a448a08a8b70ae14bb270b5010f41c4280ed405d9a07488c29a01ab8568784349bdd3c2d51d1ab828c2855da03c74f52f054c90fcc00641f3bf8061cf808c00f7880398236a02730313d40b38013a41f5d04c61caa301f9b2d5202fbd8434819ae4b46504dc0ea5b01ad8e3bcc0d25e114406c8b26740c313911e02601ab3300a9cb5e4607e8c557c04b3382880013182d4c0da5d9072095a8402c0c6c55632808043830004212e64e393a201c201da46b90855836193c12947134407fe7ca5b01cd3d99880864381f00a05e638209405c18604d61b01402529e34340b19a7ca809386317e0ca622ac585e5b641881004ef4b40668e697b00828607701d7a7a9784a18dfe2e07c0d3871041b606758269896058073d01e4e07eec6d2b04125fc90804bc3325c0500a2e9414506eb270113838a480e4bcf7e40e2dc512c08b0abc96036f52b3c00fcb5ba0411451537c0321088d904be2e81702491ee4b031350cb9a08ea98cdd01b283e5801dd0fdab410cd7191601a47373b03a01c55e821ea9c56c6b69e822e180aae5b502937b8a8807d0eed34209dd2ca202490a82d04934361b822ba4b5ec0a61f9012095a6c82d080284e71825787253024c61217404a658f2303946ee5801549bfc100e41bd15025d4f111d019d8384f88e9101cec239deebda15d265ef600008544004ee40a42012350399a097845079022415f99004f2f5b602609ef3a008e69706100384bd8a815ca63b4432f41598c090a5a9880096677548185035be80e453dcb200cc7ab2e02a77c63b865895d048023a120e8095652ccf0a717a0b71245828678056a07232093274c31001383677845cbef6c012a0c10861294f59db013d8381f80cc3fe528058a0c102036d019040c485422c8122bd2610245d52de20762d4c44003d83e3e825a0ac29806d60613a01bc21f4300eb7e6c981043c271c10986846e09446106801b0379908225a8334c1294b587a06b0a766001ee8044e820d1798ac07295d5aa031f0402409531939d89e01f498012b46c170082c8bde402f26aefb02461d42b40915ee286073ad6c550a257f03281af38603c2ca0245c60452fdc59038a6d01480b1bfb51c2ca1b8b12096416813030275e600023330a8861a5ea3b6268cc9deb049613ea502298df7b00d28ccd78088c9f0e2090c50f7a803241811002de0b85829543e83f01571879b805db0badc0dd1b697c18ec645650394121540440af9b04102861c9004d4f887603ff5e415815437e7742c95cf012092640d2b049f26c4a023780b6cc326c24a360422f01a9017c7ec9981193ee0fc2f79829d4028af8d8d040a450f202439ab2ec21c607920082e41e2c102e82033821123a69c09c491e1209146ac0e0bbb35d32823023225c02aa0516e0196e32370bcb59ecc0221250478036e021cc08ae8cce70289247808139af29fc0ce1c48140273000c9047f3187d89b8b640801210b51fa08ea50d5d01278064f80073e85e006dd59d8e036cfc0eb049b1e41382079cb7ec483d5757603967030c0b14694e0024f02f1dc0eb195990017102030038b0814f824b119178067d71d5e0790c5c46049225a41818ca7e9e01098a83f6081a829d8
private def patch79 := 0x67d34837c11adc5c1006eaa6b53044c80e4b002f050f982d7e438e803733745c034c8c4dd8152352d0c118dfa8ca04e4ef708046978ac180144da4bc166c1686225f862ba224f7612c90280aba78c1494e0460230f1f24e04567f03682122ddb603355b819407e692b2b031b92664012845d9500522354e2030d285f5017a9a68281bc24ed7801114276006f50bdf4027d013e082b19146f40cba470221a16c7c1a02521f7e180ec448a300a9e2c4660a3aac5850a4e8c72082373b85cc159870b6802df344f304ad40f5801fd2d0bc8124dd126c1926e952615892505a02c583a3d40c1e4a94a0aee1c5770d4937ee3813ec9d5ec127dd313002af344e30cec68e180ddac4b3b007be6507600a53412a053f45ccb01584aa1ac46326719a0329338c104f212f4789ed2b2c3015810322a027e66bca0c3c7f459024d3a91a006919e6c21b143a4410cb737958026f19da28060d5af2805caf8eb000b1875558036b9dcdc27fe5aa8c0942e7c600bb5297b1026b3206403241c9aa2046b0b68f0b51567a180c4998f100d3dec50e09fec740903129163f90344659ac2ca16868a321f1a260017d0f7e80213bf151c161c3214e112e137d605021ab37041baa1e7815b4ed01e0b0c2b47204e21894b01eaa3dcb055c0682b42a9e1d9da053b462bd86960168a00c724115603e2b3b7e0ab992c8480c0bb1c6472693a50e1a581c625095c99813021e249ba00d1a2faac1812c3eb2053c260f70443cd016c52d9ad28a09546beb100c95dfc001c64286c80e6216b1c089487ae80137968b880f6cbd06c158070afc036d3043901369920d01d8258cb8088803778096edc41702b590aae05bf919db815c4b889211b615fcd083798e6d006dcca05c045656b0e226f31c120b81880a982268bdc30083e4b32407ac93b1b04a22cd5d805f4c81e815cc5d1ca195655ab302d49088302b893809434cd3e860057d2440701366a3a5016a263db00f9dfcaf832945abbd01db9626d8216bce57031287060c07ec317370214283d80009b88cb40c5913ecc0a06b905702f06498e02ae884564316427df60254d074e04633636d82b28564a02d6a2d84c035520dd9048d5d11386b38b73f40b6153ea415291a9b3055e32a3e80fec3e95812a9204d207ea83b0e09d86e79186b00cc4944d060e3e01360f8ad3049a2a75a002a4bc2d41570cc8d002eb2d83805004badb02422d1900014c3278601827d7ab0b538a66a01b1c1476834f11b0b413572c43e04363f77300ac4897184fc5f6aa801a70a291012f8e704192e3e6aa80ec1db46606390f5b002dd7fb2f8236149b601131d724e11e92e0531063655aa02373953a41071f20f00105241ba08c19700302a408760808ae4d182126a083bb05592bc5200cd3d2b640e521911e020d26d76129d0c9cb80b34518e83089ec13e039127906008a90ee48252b581740b8a3029e0554bd334293d6eb9101e13699c00af1c7da807f0fd86501e3934808097335d10079a5081a12b323d8b039285e3602a38ae5904ee8aae7000f6ccf48055e19c1a0102c99304103def1980a5c225bf052f122dd80c9ad8d8c0bce321d61a9e3ed1501b73a3cd82403644bc12dd5ebb209ec8bdc60baa3a3968072cad1ac12753f46c08a64e2dc0d501408681159d8e30014a28c6c0a5c7a5130068667a104354ac0f404ba538b00aa644407040f7b41504351fce6c0e561204a09c481dfc01a45d9a982931cd5480afa388560aac1bc2605114b2768018c9556c33086dcdc0638c0aff0c1a5bb410178bbaa1c12d181a9808f0ab63c09b192c7085e2bf84400068097620aa215093047e67eb700b249e21c32a599126090a36aac0d4e1e02981a5c2c4f8352c4c1b005242438a03018b024825533005c349d0215c06350c17c0d3c32849802f4a31b80d69d1cba19505fa70044b72273826dad820c351c930a218c65f6b605171e2df81e9bf5194067a00d0e0836d460704b94d4fa8672ac12000bd554e5208b820acc04cb558bf05db09ecc0112dc2a3a0244a4b6f050e4ae1f066b2636cc30185260a167e4ef5502d176d44025cb0a1e4127ccf4d801048238e0be35d74a027f2752540b0a301240093264c5042f712ae0936a42d800b8e2c01e00f61dfa804ae62e2f0265a58730105d654f607a874702052c3645c829c9641442dddd645404824db8802538b0c3803fc26960142cf8a9609daa44a5092a2bdcd02073bd2542f09b945c1458fa27b123c8f04781ef3de2b012cd7e1ac28e0c8197082f92e3a0223b4a69c342d1c11c08d4d9c2404476c2b60408bd5ae013f856bc2031522c8a01c97cb4785624572a00e52039180830ea8d50d124125d917f15fd6c14450c8da0a6253ca0050f0fcd701ba4170780c35cf4e81436ebeb4032a3c19e806eaf4d0c0ee1dc3682527180a203dc710f0085149206414a402a861a6a49803029e8be07004c840e800b45c8d320a6c3e86b02ae8b42e82792424a8044e4704c2a740505e00ac91e42061ca869bc438a4781a1852e5cb701c54d5b0829596f0a010a59ebb815e10f8ea0ca460e440062093e700905df528146b1556e0a4d8cc67810cc417102ec5d5b8e00fcd77091247015c08084c7a4c802661a44407b2f4481007b9124e010ac0490410bd90bd825b0ede6105281e86b81b3bfd4e40a92298f807c2f208c050c3ba6902951240381138f051c25ea0e75c042236f5e069412b17014185533219de32dd504145992b828f8ad490097a26a92003d204d71358289998274a5f20034501b2c01788f603b04e740cb4010b3d59dc06963c0a202f71b531051436405822288dadc2f3de783a0902aa5d50c8663a2f04fb2e2ca02bba1b1160564b3f0b03c45a94704ec4406fc91555a420055a7e349029c8925d05693a998c0fcdd80200338f5286041e56329008a82de3c147c481c0069e2c73701f28ce5b821ab6d33048a8076f409aa379f404a559a7f82518a692808adffc500a127087800e585d0601d2ba070033590dade07a2e598a03c71b17f813e32eb883021ca95008decb421023d878bf0035c6458c243e3c05c0a4022c6802078c604027a2032f8101db132001511d0e304f52c6b80a2d26f8ac1414cc9c20a2a368ec03940658b8650a5b6ec075ca56ee19e631d9a0cb451a9a827920f03c0d8dfe0ac0a3a1b84c00c68e26e824aa6971029e18d5d018b0ce8b80aba822cc81d2bd42881354c6b6609e02fd98003e1b7c4026f2471382e0405e36087612aab000f8d28e011dbb19ec10283259c2597029910d0724e7e81e83b32600ac9e7c4609c887498009f8e22600bf365b6807798f5f60421039f604515eacb80b7135de4004999e060a0a1252908cd8d850006446d1f82c360b07a03d814b740435648bd007ec682dc0266359401a220746e012e83502823f87496405c144e7c041514c1115100781c021a3483a803263500a2582f79ee04c93cabb827999137c138cdd24a09f8508e305061306a010a3ec888131c9339414a110c2103f738b5680abbb1a3c0c49f1b1600b6f6a6a03b86b6f001d0bc405431047dd16131f1687604210eb5580f3ab1c7c2431a6dc608d2b097e032260f5101350abd642241246a0025ae869d0252267ab80928b4ddc136c7eb1200c5081ec03724fd600112c450704d71f282209fc344c300f38be140187bf44a800ba3088409de63c6802767c2fc897330dac40e81c531e02488435400af8a289825f24a04c129921aa01782cf1e8042a580f5027e0ab1d01014e7d2005defc55702297f0f285fa129adc2b9e060f404830e05504db0a2bb8c4b4582800ea9d418002d90fd4414fa1182d8116c323c021a5cfd2e04940d75600f02a9b480ac44645c132841b4809a47d43e03c2722700de9b5b61013c4910d003c6d52ba00de8aa3e88044137b41398ac1aa0864cbc8b017089a43012a96cd1812d49f36c07e2b561301925e17e8087c5118c28621b10c09708d84d03ef1a95a82748fa30c12a0753b200ab124f904554490286681d61381324a2ac615770386001f386a62805fa36d0833b002978078cdb547001388c84026a84a56831e04fc56051c9e6ff040c3e13602748d9250139c6897604b90355004cc3248680dc90ad648d00be5fa055af61b502cd08f98022030726800562513a053d038b50192207ad821aa717d01390541700910651dc18187f1010032c4432411d426c461596f51940b541c37e01943ca4942774b069619ca2880100f88825b061bb0828031a01646403129cf2001d549b91821cb0809c23861d9f600331147700cd67b65842a32bb601314d419827a8b461504ae3a09b00aec3d09c2d611558c0716416dd0cdd2041d00348cbd800abceae2806b0d2a0901e2806ce0072c314b411a13a2ce04542d346043b2e724007dc34444215c7feba042c4274503c32f55680c9c254b410692543c02f62475702378325e024d8117300629f63d004390788a04d42381086688233ec022d02e7a0344f6206022183c2b02471ed5d0082ce8e5e17fe7be5d0c6245cd881a48d2bd813547d08409b410c3d089c8764000edc280c4130059a9019a640827037d15d6f0067ab3c203330a485228dea14ec0c0e566e5016a1b2c1c10c97b8e609984e4580cc90d08701424040c00eb805584368857ae80114145aa064523c36c0f6da694808d2a48960a108301401419fdc240ead254e60186ee63c046f14afe8066bb98e4003e18120020d0b84304be27e5401eeb460080f0cd8d1804ecea5ed0471414b88998b118f00dec0d5a2082c062640488458500e4f90c5a8010d48e0e00db0751f013684a1901fb0499f42c45e1002041d0341a0b817063381a4ba50fc05f9ef39e061af044d043f27d0e0196ba53f04e0185be619820201804694ca4f825f87b12003ae0e9b20938609130c0c31b2181bd8bab1431a886bae07e2ba56503ba6a02580571f5ca4224a110cc084259a30011483848803902fd1c0ad5e6a18042c4472902c77a81d06479065d0296998ce20704b821200588385f01d782ea900be9df87a0654c9e1103ec39325012431fa080f88fdc8409505685302c83157a864615c53812c46c8da1772d04b003af64cac01470d5c44320cff8da066edb581046a47e52011abe9424050e0a07a182ab801201de8063701c3a4a99c0b1979ce00738d1906041c59c3f823c9e64081264c40e606c2d258503c819f4102112b43780a8ddd28a258af1c080465114e2825504e1c00f480dcf604f6f6884087a3eb8d858fb2c7e046308f6560356d4667042f5404c00d43da61c0ef9921c004a2f90191478004c801f8af525c1228b81e4194c0483204a510417023781168c11e8d9a0a074057e88130551143060517d88c01f9d442204f8c4a6400cf8105a00669f2c580be9a83ae000d0340701ba4577d012693dc2c2c5c015b619382d4af02ac724ca01b59baa50017d0a61a1788562670a9f6731400113f350802b203808050cf2c7612535335a01872819f00071c147606dad841d
private def patch83 := 0xd0ecd32206cae3bb400b224fcfc0a5199457846d811f9409e52174a2b3e2141a0d550a5070142cc210413d5a41f029ec6428b059e06c118013b6bd900a22463be0320ddf5403167f94c005a81bf8c236e6c26a27a2c56f208268cb44814d0cdefc097e601c20b264e85001e0499d880cecca5404826680bc06b672f810c6c7be718249bc30c415406140e07fa1df57019c9b41b808d3a9ce413f99b97203073157005951e607807e837f7c0a6900f4a0b005f11204eb61cd10690a7b72006fdc8678069a9736910c7984ce813ecaf4bc0fa9f4c0a06a3204a005950263f8153a2fe640ff61811a04f4897a201ad9230801ae366bcc0a165c080112b2a9eb058432605007a4b372035a49633c041647fc901c42e7e50027cbb6c411fde60d2023736c410c7773ad18069c27b240c223dafc08f8ef51e01199b40c00efbdebe8137dad10017d90992e040c5557a85ff1fdcbc0d151fed803b732ca1146f2e97f0045c07ba40b890971c0a60b2072053d464cd8634bbc590115c6fe320ac417dbe0566364ab8510cc30205265d601405a922967057c32c3d0162004ebc10cdfd1ec0577288cb0adf3bdca02bf97d000135da7a080ae07885c010a61bbe01123a6c540cd6034bc071b17c8c19d04c1d18505b77cd82abe2cc3209388a2ac0486687058043b10df004a0fbf7c099cd2d3d035a8da77817848c45014f932a6c10673195005650f4cf00914d127014717208a14233004e046c7a00c01179a6ed010e9fc808088849b1a010c9a05c02938bc8cc0231ea6180820c7aa9053a10306820d9f0c5c00954874204292f464095d9868f02ba91c4640409337500b0a2605013f88423c84cbcc044013e5533980a76a3c49021d365d9027a9999801419791fe00cd21e1f000f4a5d681733a0b8804d57e6f401ff1e238024f745838070975f2028d63045c01bf33c5901c18754402789a69780562649040088c876e24d43813f0197c7a1c01155eb16c06748936801e89668f00ca026f245021f43240a300ba4101748c52805ca30fbd41218fdd7e03ed2e49601a1942d00628bcb43807265b2080583248c702be66f94827d3042a8159cd90f207830992c032d76555829d25a3c815ec450500974176b2057615c5c02bd01c1700e8d59e2212be7a7b10c964594b820b3b477815cc511b617c00d34704d34052e02b29ab05c272987ebe194cd7545054945e2e01b3c572e40ed61996e09eeb6940093b403d681a84098680476608e0037b27d770025946d184b491eefc15cc51126174b08966013d399d98644b656142f851ae2a09c818e7804a46e83686143d45040b8dffcd20972432a205573587a8124ca31f02c8d88e28091c3cacd0553000c484554c023c0c7de9d0207c2c82ac0d5b37a2184293d6bc8070a569ea04f9211610a71273d1011d93fea428de2ec16040f19e0401e695e038d9209de08105525dd61a8a8800801458773b820c3bc6a8329db50d4164d1199800f3944c1804a49b6a0139168af853d102e9f00fe863440011cbc2bc34515786a09ce9cde10d413bc9781ac912db015ac5f892114d2f065000b97837848ecb90cc32793eca4053660f91038287c61853948254812b1ab18219c2c382d01f64dfc10246b306f40cfd096aa02792d47c09029529f011a4746e4107de62920a149259d025b9169201b944135c31b9cf84c0505224ef03078d65880cc49c554356c5c22206e5104bf00797418785d03cd85c506151578083eef1730c9465cd10169c63590097975e922856906d20d601945a00284b52481574930dc0a7c1919c055f0ec6606a69b804814b91b97a069890f4002b68fe2106b18450f002ee598e243a505a8404b7616b8828a28d1101584228500abc0aca90c3e2dd75851049908412918a322034f288cf010f94e7c84e0358c94323d3ec9e08c85feca001f04fdc81d188fd241518e1094032d10e42016e7fd54019043e5e406d13cef80a9c08538034f0e1b380dcb67c705454973ce20ed241931006591b8021b2cd9f8144d369c012512a86c0b098bc56027dab22a4039a529f0197c0767f023f9185882a41503d8078dd15d6039520584016a8eae6014247645c09de418020544d32fe23cb48d7e8530b65bf407f9896740aa2028e0094a948020027befae433217a2340160123b20cf9558360246b5f0ac0049fed5210ba4fbac05521b02382a7909060016631408008c71b9f008a4cbc190ab4a00c02a3db75ce0692d5ab4006660fa78193b9fa10055e4f83206d6d32a9016488d1485ba985d0413a9442a43a66718b302a48de4c02219ecaf41295998f61a726bc48031e8945701e93d160c055e4d8a2035e23ba2031319fb482493125f811c99435430e326cea03c04a57a122838d31805f64c060039d2407f018f92a480407165e8c34850a8280a8c42c0300f3257d2029717349402162046e19a24463f02d2896a400994981fc0935006e601190da45051d2a0c08272a5c604144c9135e051abf31d048665ca4050e9ecdf00aa5c5d7809da89d9b054608633869606759cab3a2a9ea15471a00301a191e1e0403c943c000d248a180124d2b2305380d08c01114397ec13ec96bc0113a9e7720046491bf01e838880011c9ac984008f0f22f0ba1808310a5c1f18842fd9a045c003cf0ec901078f4b80508c605f80131f6d38099cadd0504fc072f20176c4c10c0b7cfaea0038c2db9503677cedc85d7a3ebc414340c3600a7034c7c08699240f00f547936809ba2e2401367204ad021357ba005ae1d2cb000187873a01d6b7f4904c3540ae811246849808aa3a044075c47f1d035a1f3a08081c873a428aa2dac6006a9737100ee63397005bb67c1012595cb6c05cf0f1070295826fb8142c5f1b03448c9a6a062b0ad0c00c877d5f8c3b379bdc05d6418fe0880ad64203a17e44e008dc8712411397340206aae8e2f0ca65d08281b129abb424b15fe9803e50363904166e8bf02829eb3fc2d260c9840a4a55c6c04db3e0d78412c398480c7d9dd620a425b86a022c01fc001294514ec13793c93c1980b044d0cef0bcea021b37c1e007fa1fb7244eb1643608c97bb48822bb57164416dfcce0076ec62680aa2797288411c298900852340c814a8333750cb0556a00109c5b4901008e4d8e244ed7adb04a85c61600951bcdf007ecf0ed002310f1ea019481b1b00bd88fe242ab180de001baf329b04ca51066023a8939fc015e203c818a48ee5500c68f62581a7202c481369348120a341a4ea08778b4c781b33ff0fc007e3822e0a3643031040f7165881d5b3d90011e5693180a082d15d0c0e71c1580f7c4b5901360263c405cc3774e05181d241009f47022c0c6a0d0660a30344720434662bf09a0bc57480bec0fe9206d2fd468003e321be00563caa4401008970a0790ef8170ae5271a3828b8cf0e432bd5a83811e6f46850c2c6c46685c9bdd01c5430619f20578fddd002d24958f805834cbd01015a136217bee156202078ae420a4825e7082fbdcc90800271c00b01307654e80b74436540d5561d7e0786e497503325eb5a00b5b32be4075579e1e0a260d41001d8619810a7c951460019a1fb6e09ce74d01047f39914818e1eac640ef5d919e15c1064f103577c2940246a975cc115973318163f0240a1c6903536822c31f2b80b9dff2d40a160804d00aa894bc81881f4c5813ccd584203acb3718043f626b0822ab0c47c07c8b0ec6012ee0ec104dc03ed101353c98d414004a1e0073ad7df7028b33fa206139dc9f00d9df102409a42c5b208818c44b042645b3fc32cd3e80600da21f7b02b2283a1812343345c1319230e608388de6204793d90789c4bbf418136c67b120942a60a0038e519540a7e1240ac05bdbbd7219062863d04f01b2940a1fa628842e15e58fc08f658e3104413a72e002d44d50c0035f3c961686d0e56031f7f61880baa53cfc13b4c004e06b8f743e02db8147400463f68b42b96041a20924735e1038d77e46096e998ca00e21cfad805450413004845468c00194533a00221f8c6009e8398a902de81a2001624141e410419ba8c05f4a76db00287ab2c02432bb01c12b92b18e1207154020358750cc015541b1181160844b410423636f041b58ef48238a925cc01f1ffc20075604ae5040f63ebc844fc52298286436eb219967f45301b286a9a0204b5033402320c3ac19528614c1be542f4401e82cc8e81388969e80473089240c6a05523019c38e794101977ba401af0a998042e5c6ca01ba253ae823ce13340091e9415c02a88283c0214b223c40fa5b31bc03367ff44044546709862a16f914046a2680e050cbf2c8025a32b9e01adbc639023fdcc51a003f0ed5110bf50197065117e6f8060d46e4002542ff660bdb1c35e81fbb56370137c9e19e0844cc0a0046b5a40682718c53c040d5b5d6c164cf68fa029e76d0388a1924d800ea836db81920a188004ae3aead01a7257b1401f4de6aa08d4aa925036e6810a027203a36413a0458bc0708eb86602bb7d8ad02542430b00c28c8e1405d6e89eb016528bac0514b6ea0427160f2b80480e4a54004488c3080e11a8d140259f841219183c5f00208820b20229a9162004522100003b89132403f433744006f94fd644396209100846c64b803aa71a0e024ea4c03c05aa1d0c6039d0990403fc4492a86110279e40e51bd2aa0132e8a7109cc6f73f802c4420740d1540558067ac1e5f01ad783180083c3c23c12b5088200894a159b0a7420d9a02651830801015961c40672dc1e4008a4139e808db2fb241368468e6043cfed840475466bf80eac2a01803b606b50092e8f09f047a3e2d288b1c1b5700be9ec1ca00d500dc6035175288006a178d38132c8f98818f089575045a1531505fb32e3e42de0285c0097268cbc04ca29420826700f394245a1a82a1908579c80c390a3290075221cc42f1cb2d44046e88b13043f28f1c824324b37c0a041665e02c10496d14a540622025012e62c328508866183aae59b005d06bac06640b93b0091047e70084aaf17d0470510290208b1808012108d39a033f0987424aa144bd81afaac9d40f65a807a047702cc103d458efd026804c0500979ad4cc072ce087a041b4e0f18002a6ec680b05e82a804b501c5003746becd04b518bcfc0981df3b2098a044f001574af8c811fbe661811e536016164a33af90b704734e80758f0d3c0f31aa13649845084d04cb1561201b93814bc13102a1c8095c359530bcc6aa1c01204062d8258dd7c6c394079ca703876a4c6853b10ec940d19a33e6098645c290cad1f0a18a538065b8326cf4982044d018cb0445580218186bc60b000a8a468e025d0909e016d83868823c25128011751bade02c43e34303436eec481ceb6f0bc0d347e5ba0007088df04bc20810865b0d0398474a08912084cb7c830bdf1c14301cbb6b2c4453a002de011c5734001f98144309e8b3e0140e74595641364cde9504bd00e2b8da4b9d150013c6d68c153e716fc03b51255102132d70ec090de8b1004f0f8cee0393690a8023c17864005d605a0608f08b01204754267781eab2d02071f08cb2e08ea8ac7b00cd82e5986418396640005435f8008ce424a01901699b025284041c1280b782c095e2f03b0c355504a862c21457412a82a99e04b6b72a20355656e985a095bb202cd1c126407a680a4203ee3ad1b81a235d6181218a5a9e02c80db37049d2d400018f387504302c68c8a02710383a02357dc14014b3d50200f09463fc007ec8ea40ca51fe0f023f0236280785d33d8077094a2b025018f8a024f9131040ebd9b9320672752ae03886b038040f1ffc580d59ba17c182e21a3000d38164081d5a2f9101055600ae08f4744950b345812280563e0640287df404607740a68102671e38401959e7aa44761475a412f889afe0bde5fe2b022fa2218c50694524e08ea74c87
private def patch87 := 0x9f2aa2150545145180a928c49942d2647914066c9277b0506295418202915d50004e414bc1134873c90535522c189c0b26c4807fe62a8606811ada0042f7f4b584b648192c1279c8af21904f540f04f367292810719ef1407b660ab62954266e813c88a61b96383d93c40622384c40944a1a950387894d082ca0fc1dc002e6f1ac0af843163025a8df16004fc2ab343261b938203ad22e180199990a4810b47d8940aed5c6e808644bf310d931640d8148c83760021e6f8000675032600283962788241acca1802ddf7e001a12c5ca40d9106e348210bf859c016e62aee06631e13f04d467cb50198c8812430994b5d61980ade4300a29b61e82a7a7022015b5008181aaa31ddd040384a39815947b7242dbe2fa7e0174cff6b05783525f05824498342a06590720366c936a056d082c6009f019f540d3a3d08419e47326401b1073e7825ca689d00bca2dbd42b180304505165ea388063455a141628580881752ed67600986cdaa82901ba85c007dd2e5e19becc92b04fb4a9090a8b2e42e85470ea4201816e5e3b0c643c97481b887edf8154129860084e916fb01959941180cf4c915414ed44176194695e8c04c21e75a82081d3c882911846be0600ddafa02bf93c220494c5e9a0160c1c15a06fd160f1092f6bfa780bd4868300071e7e18197c15ebb05693885f86263e405c0094e6f821289328a1058214e1e82c00752b0149884c441308b638104f62ff2f02842f81f032a1c386a0a00c203e00a399c360208aeaafc0d34926fe065518173057e16034018a3a4b20007c52f9e186a39f1d034077b4e025835a5302ea560e1c0a569f12e126b7df5c02af1f508c2b7e4784e0afa1548d035a321b88002cae6580dc227a6007db029470d7e0001b8168999e4c343d11bd807e3064ab05015f44485702ebd0c14994722a09865969b0a8a69b9480e00fff000f9dfd31618feb026c05461e2e38274b183702fb60821e01720abcc00db0f5e58155c9432cb4ed2d9a815f720c12041508b96829a26c37407b92c72819c2c7cea05430b2ea009433dd581285ba1f40062067cb03ad8549e02a81b85100742502e405572508b15354e8110e9b05c7bc06fa3d3f60aec2941105494167c00db289e2c13cd8290e0028957a2033728bbd80f9c11a841211b4320033f2e49500f69708f82a493f660072a04d60067d0ddc00c617725c0a922096ac35d42201c02072958b154743266022dbc20e0046981ed60644c5b1300fe8e71006b984f16c6fda06860043d27d20014f948bc8255af979434fd012620aae07976011192edc01741c2e000b0e0a4ae05fe1138d0507494e0919e255d380622532a2037b219c8041d3438602b70d90a833414d3f01a149819e12ca2e5c686970657b812f1a70d40352113bb0cb330f4986862745e415082fb68080cc6e8e027a92a4f0051b58d0404165d8100221211e401418f4fc81b6adac282c99ffc6a021cea30b0b5f7653b82ac98923c00b20f53e0a2e9157308e3065df8129be5aac10d5e51c60a144821b090b7ef618287aa42641099ed11403a1261460c006cf1f829d21f12c1324d2cc216a2dceb109da5bfaf0024cb50e41500f914019a8c28d5091610fdc851ac8653414ad201400800d026005403e41002a38495b43548bb8ec14c296f7101f659faf0256095a68145016c00086c6fae3054f2a8690581a97cec06e55d6d2042d2351d04b402b4801a4be68a026125293e09dab48be1d005621384c7c6f77c325da99d803492691009038f6e9055fc387982fc8e4e1209c4ba090054a1e293015044e6f80026568a80704b42f204f95700f80334a24582de9faba20a0c9555404e758a7d820d26bafc4caa1daa80874ec8ab02748132c01d7901ce42e9e0c80003b6fe29500e894e040262a0f8a014791d1760a4487ce50491608db8611b7774c0dc1ed40e09d48f5be03f166d30017721dd5c27d5e1d8a1aa80901502f73b7b0061fa08af81258275421477218b70a5b8cebd86541ab9b400c25213a055e4bf8001da906a3806642c98c03da32be219fc94d521bd67de76823aa9192c0a2444f160468deaf002a58c891863b9b0a74141d3d01e1a46035ae041b78a238007c8563001fd94e7a10f713e23029a4f7a78505c258f80af1ec4e0021f264e50acd8be6a82a11521c414451c9de149f1fc7702af65f8001c8bc57e4215e4f93e0734b1adb02e22b7b68a912022c415207083c09fc8c56104d55a26582191a7b4408962e34c0354cdb2400ba8eed184491b6e604c354664c09beae8ac0c18700d482589829580919f2cfa013321d5802a18d0328219ba504c1518140420a882ec340b4073f31809cc05a04540ce432c037d23026044d7141d808e37ebfc0a1236108066905d8402bf735510081c6572c0b90ca6c005cceee6e086d92c4d8596c0b6b4149839adc012eac7610c3c692df85e5bc26242d15ffb5a16091149b03e679a820a9e8162a82b45935da08c48be7501267eb4680b948c1e02386498020a743fc2b0a9748fa782642ce318046a471301a367888d02ef8729a80102b4d701300e243409fe8214308f591e3a02632b14c840be3e2c0114b22ce5041d74859000b47e54c1328f13f2180cd91db03c8770c7069a05b3400fd9bd39401ca9c76b035d83454827e19467869923486c0a346810201ef8f44380fc985e0402c612c88171b00c5d048c5a4d6023d1e799c030c3473813348f76d04586b08702559319441115b89e6005b22ca80d023f490028205c6dc14584caee066cb96e100f58750a05a7398918133d3caaa161b0d4a602e388a1f8da287cd1c32757923a097e9e98705041b8d1807219ee282a1429eea18c0d0d1f018d1c3c782860446400eb5e52d80185220200cd71ff03829701d2ac14908a1c00a285e5180bc673adb051026bd3c0f1988cd6113ea1f5f00a290e2281d89bac040e89f78ca0722c668b0b0c8660402901592d04d260d0e608ac476a504bb488de81d83e60fc5458ad21e08d4b15e804f51a0e001063de9bc016a01cce03c91c478090c2b1c586419af96c21ce0a49809562224b11ba10fc4829582b0803395042c0099e515fb052702c550274a570600ee1b0c3800e9135d204267101a823d9a598c0670617120594dc2a10ab528fae81df3c44a01448d10f609e24a9ac0c1572a03028391b58013e484b2e092cbf8270cf245c2d82433150d428463304a02f71d8482d1f1d85886841d20282ea1e6a600712f397604d21c0fd0038c7a31012496fa5208d8ccc3c021d8c23185f9ba728c1414b8a4602c91cc8608960e3c7017c42539002f63d08a09fe7944709188ee1c8057c791d44cad0de30147611374042b4a5380068c0493c0f45425461a324784804d84c84100704288382eadcbb7617ece848e04f3324ab00f0b59b7c13e0e22060a066d89a022d8a47c04b51fdda4053638858099c9e43102f684e2c026d2531fc10f037d581475138f10af88406a80aac5e4f8143c512100534fede708d58ce8e86609a275c065234854080ce340a0513206300108c5918c26ee320ac0a223f495015d64b828260a8423c0afd92d8e01491a4fa0a8a72b3e8555c380800e15b8c26029ee12c5039701d8600b49d5da40575f0cc627de562ce04cc4b258026307f7b809822303609961e9e309bf0ffbb815b42d2e801ddb25c20656beab20483514d4959d4011c40d71f59bc0a220e42714ec33693026fa02360251a3194a072eb169301ab623808262a670a003d2340800716eb97c02457e504008b3ea94c20e87e6fa0425055d002c25577d00038a5dfc1098fd4f41216443790cb90a4fd020c36825024f91dea414811147803fd18363816bbe96f420ee329700814106c00c4515347004b319c1c018918eb011891947b050a06c02026293d7101414788d609b2818ca04f3102a48de1bac19c00b48d6f210f51651f021c5f57c0a142d77ac13385437e02b1099cd041c6c0070232214880450a25a8e12171295604f32f2428a0fb056d80090566f20904b2cd4039a6212502800d40b02266133a806ba0971400ba30fb5817ec0a02c138cc5212062cff0b4027708ba9863f06490448bc95eb000b90fd7e096c503998a511577bc1334ea25a12d70fd5301108ac5e827b89437c0ee11d552085c42a8d033f7d43a80c741774012b0c738a090e9958704e21f0a402601ef5001141890c01632ed9cb02508605c009437cac00a2e1281801b50260004c344a418138bcd834007db0d92194892929006c8ac3301e41d6acc225d835fe0152ed6790aa95ff60813bc085ac09e92de2409180f219000f8a82902778c82b07368cb9901930a0ca40b8b6d0e7064613d81010cd9481a0784c06180c1a616bf05d63a10ec0319ec48e063c1e31d01bc884120027c414e4088e04b3a257cd168404ca3a270017c944c7c133c42ae604161175704ea1e64100a88f8d8c044a033d2095e089c804961fcf780234077b81230b73d409c21e103048e5124205dfb8b0b02fc4eed0c060e9e2d503495ab44826b1811f001ce25094006312802139c73e1b0e720243140c7df08d20778a466204e80102301343bf8202332219901124f1a5004e010c69015914bca40e7536d1207ccd054c01578746901dab6557404e60935c094c5e995017d033ae023d12781c2b51fc8e21560beaae14273e1200611b1734c0ab5cac3a075ee208700b487873826414e41812512a94420caed25c040441d2980b13cb8b47268d132008f8a3861049849c0b044fc3f0bc12ad0493a091a9945508733b3a3026d811204079c9968c18b6b1c0c04405b87c00ae39a9a0029204b7400508273c0cbe000ad8607b280b80fa92749010c10e0c00aaf15f9386678413d822bcca698144506c660cab27eb901481e0c4829719ad2201ac53b51023771126017abcd4c429c6048bc18ec92d490008860810117256c202fc9a084a00730e08c025880488020d21b89c2f25a7a4220ace6a6c03b66e61c010741b0d82c39c13b4049103c5a008c161ab024024443400be1918015becfe4f02927f05f02640b23a003206a6a8048443f3400575f5718172bbc5d8120cfaad8099c164a104be2d65005723449146861e93ac4884b542103bb6ca49810ec0e3501288f893c0750092bf01173d59a8157bd159011bce8b62088a7f5e902d77c2248221ace078132c0e0bc12bf09c5f030f758ab01d2b6f2a0303006ce2069ee94b703677305480f1827d00060a0a24c03b4f8db709407f8ce80bf914d0c0429ffb38178aa0a3311508464d02108f5944130870012089073de804ab04aa5805e1becdc2de8dad6218ac36e0a0ab61358a0600ad25f42f719c826242d0207c04515325582238a38802d59cd842097c24c60003e808bd01f721d8c8468203248011b068f9045b324e800738fad0c03dde8be2088a95575048343a2e02252a006c41ca110a2164cdf988030675a8880e9814cdc00793ae0e021222743012380aa60202aca57c0cddcb1f00168fb1ad022a393880124bf5010109d22b7603bd000e6029e7bc1481f7b043d4006df4b6807a8cb85b113882e21020f2d906821360e8200058e7a3b001c83a04000641c114080c8a64e086664601045d330d9812b1d8c080879cdc000838b14ea103d6f730000c845d0408b55259600c621f40045e02ef000211d0c9c4f8107c6202ac3f7350445462b98628a760ac11e823b3e05727f6dd1c6d45e1b00ab37993c2e9072532002f0506b0487210ad8137b9475c2baddb87600b9050380b267363680e5bfa33c0978ec5f200f2fd56902ae587480182b547540f298f984029102c4803cd6423b863014b6ac05ca0195406f6d2931036959f0c0565aa3a4812943f07808c47bd35007e74b0b8010a94ba84156039c004e0892dd02f5754010097bf05200db5b292a1212ea20610938086f8a129df74829cddbab6120101c0f035a0775d85ad9d1a580f818002400ff0205b027e752ba054739f608001e0404606c8c09d3
private def patch91 := 0x15484442e06ee4738d008573fa481d746703c6e59fec98050b2899b03ce7b726016d45e88c15c8e52b218ca5c715013a952fe02ca15415c3361acaaa0a3492e0e04e36d63e00e3286ea40912658601aaa15a08095288d5602b82321300446662f415f22f3ae016e9052500234e601415c8eca682b303307b1402317a4027f2f268826aa6c8fc04792dd5a050d3e524825993db6002d671842117b066e11536518b785e04117b0162cbc020054c61fb100f39a4a180e2892f541624b515c08f47b6e905225f01082912f80040f8521e6809bcd980b04ee6649b8273102a880222514060681208dd005e99aaf02850489e40a8c54770090273ee513fb41d978153330d1c0ea5b5d8a0ab46a59c05892840902b91c43e855bcd9a4c061abaf4900889b25c061e2eeac044f26a1760b1c2cc0702f148bc006c314a120322d95c5002953213914ba70a3f8264a9b91413087358016f71a80202d69366685f5927d382ca230b4a08b2cee5402439763e00c684ff4414b95b99e0aaa9484d00e39ac1306c29092440f06230e817930e4fd05075da9c014cc9c4ec096a2cc780968e0ca00c921ed72889a1eaef8160c900161146447d201a890b0802b29f72a412f85a57c042b2f0a30a37930cd8157970e900202669d41948e484b0c9d7341780054d02d80ffdb1cf819e0ca8120165996120abf83e36806c5f9dba08d87fed804028302e86ba8da46c136958bfe015333c6d05722e26206b19f00404289f8dd800892e17605782525d0a5138d1e42ac64e8b80ae06682808b3243e6027d2138a02fb49ce821956dad2e0955907080527cae21009f59068a0115334350ade8910289a1c0b8d022e6639c0078eb1afc0d40314dd80d9338d504e162993812c09f79904833216a01db40273c04ba5ca8006bafce44017700be40531a0ae5c2c6e3a9da044b2c8090ca170a3985b90e3dc815ec1f0c400c2f030d057a0583602bc0ce16c06da4fb1a12d8c2f6904c76749406748919e4001a31ca203289ff920ce75d6b700d3ca35f009023f384189ef20f402fe32dc28992c740f829795eed405526af9409bd95e8b02b100755814a948838314c007c903b4129ab826cb320d092ad8e37c07c032742097a0e1e1016e324c8c0ea9a0d7806b51744902229428a86831e881c2156582bc1a24abcfb014d7937c023db8256814b5053101570eeac7026545fc485d3c3a0b40ba23e1be190c7a2b204844d9430639b387f015040bb8a063a43b8201c9587ba86b304a46835a8968cc0152703b50552242b482b205248033e558ad4021714a57022694c1281a33f68cc1160c1dcc0212f42ef004e97c20017447c01c1480714020a5a8b13d05254e46880b2b52cf42c0579e4c1ab40cd4504b361ece057b4751ec11b953ce613a62d7b403b584e4c847529de18250c8d7720aa007d6c03c669d4801acc4c3740dcc086ca0a38a288c036268f6802b481c02c15a04580806acc4ef40c5b6c2e6064c1d9a502d61d2d060ace1202802ca8fa3680b14ad33c154cd00de091c2a6c01b2082f00809fb06d7055645da18147f25c8803308b81c8276ad63f028924921806111a07203ed7f85904a93eab1830a1d232a064ae02b9000d6c59902ac86f3f401c252a7006c8b830001ed161d585c9c0269813797e8fc126f2813802f07fd21828284b8840e121a12601a52c42105562982402912562a01414d13e400ff2c07905085442d804ecb015c115db3358013b2c02f019694c1481cc1e5cc8141951116034031fae0d2c41e80824f0b6a90299ccf71809929cdf50175057d882a08cf594059653888039327c4d003d95c000c3b885ed80492550020ab0130b50cc363c218414c6b80008ca461a8006529ce004c51453982a183d5600da1feba42a5a8781b01419309c028c1517286b5e2d28a06060a378154a1329080f4c8258c0ca91ce8625430c9fb141751d59023f9dca5428822c3be0a681b98e002d9408a05c58bdd28021a519c8197a2ae760acd1dbbf855fc6f03814313816409c81824019f691a759081a6be001179c787802dd27c1300cc3e5cc01ca4183903361729460aa42141301da92a2281c9c1f0700dd2168dc043f1dd5c00c38373e053f301c9c14a9020e408cada140089d94063008a3c2b601025e98ea1a9e234190d144369580b249c12008d6382be1822ec946033a53d8b8103c288e0145124828008d11a3104d5540b680d2842e883524608c217e892ad600aa87520829114d5dc11c07f5662910d440f1ca460aa501c538993c34b4ca20414203b79404aa6326386513045442dbe1098617a4adabd047f6b40c00f5b02cd02dee0e8020a785183502388a4d881adc2a1d808aa39a30032b23c040d0b47261069c8b440807bd296d609f48118204ce17d20069e8d12f40a7a3308e000667798092a9282c8ea0824268146c363360a7e038ba04d92e50a0a7b991728043a4990e2752f8965117b9165a028c898660233a4a89218fa8a25b04456fc7c0a941913480f8ded03022d90d227016246dbc068aa081f002e23932a0970bbca604841034a0686a182d4037e4810a196c995d2098f9027788cac1c91412f56d9b20126c3738052e2be2b81973d98180cb2122380a481214e0afd81adf81a935fa181018d35ba09507922e03728223c8118c327940ebdf80a2123ee66dc12fd0cdaf05803d18b02fd9674f61406ec6ac0218403b5001742d8b813c52e066283a2cadc01ef4afae00dfb53bf014c82709e18bea862301189065a0461c6d5e41420fc17002b32080f082168b898210aa09a4089a3023405820e3680d242b80682750ce7841040bcda404245377c00f5479b780d0c753800ff5d1a12149c323790459670a402958b90401129b486e066d02d4500ed7576200fbc6c2dc1248f8c62000d1c15304a85c4598036930e3c643d06ee82a3c3d8ee0cd950600023aaf062c024a3d1f6081c36edb10c18f86d020428ca040c4a04afa1a4a3a44104ea078ea024423b8583400922f61836c79f310af7196d04141d8df40c502a69809e47554b04320c36082348dfa3402ba3f84e126ad270104126eaa904da44f63c05657ce5003989e74c0277864c10668a8808c0a9a1ba620628df66e04e31f0e801c0bf2274062df64ce07c2ee448014849bb0087c3fd974072df14d209c24fdc5045c68c2d05873e873414645e9e00416a833700727b3468189c202ac1289173c600d06c37e1ce94684981bcb977f4338d268122a223fd0c032751b7c028c08e3bc0df1e530e2a203451a001c8f40a861b36a0a00d61e13960a3e0883104184d73a012d40f7a010e5a823e07dce9c7204bf53e2e02089e9aa054706182408b457a8304f4180c901bf1a0c2c0ec9e7106027517d4811d28ca2c84c91d4db011f57825805a50517208d8837100211b770701129a688a03a316118086e8bab2826da2643024b8c46f20115119b804ba50a7d00f74326bc12a8fcbb60a004613202a3870580238afc4881430a38d409ba8f42004ce3a6c9827121a31c02a9f8cb80a243a8650ce9090d18943c3f21824763686601b51754400fd860f18243a207fc0aa5a3d6803a6a7b3200e1878e102769305bc2769ebcb409e40d57703177f4a402480629140a4972de403f832b6f02917fae80943c3b1983434668e603e4fe61d0d080827686601a16fc4c3e0320c104ebd71d0c0f63ae5064389e92c3151919b6047a84f4405010d08801433989b845ae2e1a622fd0fd8501818be22840846900c14205114608481b6ac086e073bf82709ef3140d618950223f1138990cd83ca8d827e14a28c08c1fbbfc1a100648900c88ba790a8405c1b40cf9fa13c08c0c4c5c0bc20457502809120c421fe3204015a7021450116884bd858940616c0fdd0952403cb130a90cb92eae1817417ccbc0fc85d58e06b4f4533032d0c59382498a089c1118884f804b2d42af04f22ea138542b9199427c55ce28143d0f4c9049e0a50905dfb447880e999a42812547cb5803952c576067a8c23b823522e04212d6a073314d041a3f8d3babfbe02e45bbb8c06f4dc5ec02f37d8b38082a22d3c5384b822808fe5722504e4122aa064c14780013ec0111a09101ba2b04f91a01582779520cc13ec0202c092aa84281bd80cd678e11b3a39033e4270fe04181a75e10b48ae3505953199f80d08a0e1a050b094300c59592b28632ae829c2e29dc93c333e74350004e7554301ecb5f57403e0a7ecc070ac0e5103a27504b80239ced6810c58627a10f9140c313423e178004f0c2db4102da911e174687ab3082689a7181ab3d409823660db8c0720032ef04f20f00e8177067cac12b5201882640fa485046a428f50042bf087c0c0d61d7805cc837060c71510b182658285e033801ea0845e8f517003965c7268e4d26c09429ca099e6161ada62a033d766b486738bf0380e39d409c09c83d41c0c255d4bc84bb941d5c11f9461e001dafce0401d619faa00e7aa2c282ded1ed6219c040068047e5028302528177240d1568d1003e0af2fa004b8846282049809f412114689819865853200ef6d95380f343008c0dc9c72d809c224c8d0c83384e3054b3f94d4231a0a36009666415401af7d8f589f3b5c0bc12e0ef192074edf11904326026881d8b7f35005a4c3e9a19688004f10345ad81016dbec37c08961102e09b43b4810cde1381a8a422245ac1269240a80840c701509c16f53f8173bec00c0ead6846803450a4ea045403b1e0241a225842d49dd05812f30cc000cd40f666003043c164934887822191a78d760094541880250a1725043c154e1408ae799ec04715165a024a0a971831943ec36057462b13010486a3705c234572032e4da8a60744c61e500a986e3680874331fc0fc994a2808ea9fc9904605248382412444283280da28202d70218809c583a6f823424e58832a45d2fe122c217530c3c3411081a41aab600a8dfa850196a22d50003855982061da2179c29ec5a654358662f0a0bd301351025d1044400d15d9092047a1533601f10f5a0025985253c6f7577b640564fa89a0cb03562c09313e15bc11891b2f001370b86a021d30794825f92c1480a30b562e074adc00c126b4f9710524b489cc0fcd940f0132f07c0800fe2a5a18527c0101c08bcff620000cdc283082984e5001d02129fc52dc8298016f4e00b500b15657a8647a080d405920823411bf0256204305807601e30b7a6422ee1017c584e99db0005a84a1e824e0305c00c355152405dacb23d20ec82297813909fc8008c1bf46601906f732009184054865a09737c4ff98609a0842b8041038a07b5e80ce28abcc0b99abc14040ef15c80446524728a33a3f4180e51364ac005c1e34603ce6448e8050bfe5e82b59e68c402bb03ce1039a12f570054be07242095f734e247afd8560c594c2708072c1a19805e58e54e207a98b092a926a11b8052c1b09021de0d1120162ca6a80ca32da0205163f71844360d765a07bec78800084109a08218a4e6480d21c902800ea48b3b133b666f301a08ccb540d8157494008b06438045d0fef089d7b2d4c01134b93b210c70604b0be66243301a63872e01224402e8230a6bb2104390970a813d8ecc3c2ac9e689c1950178b4002182a1002331436a80ca83cdb60252ff530082b8263700fe0cdc900f955d32c046c6a708016e06f99815d950bd00f211cc5418fe515540387672a8003f3a088c107128b3c062c25adf0c4647a9f80363da6d06f88c049e3490c4e7701c01919400ed3e84a40891f60c0029a563281b4426b60806e40a26c11e83eb0208b67b14f016e35f8d80a026ebc429a8ee5e000f694aff0282730d6844cc0929430b54a94414ca5570211f07d85e8515be51543270658da05baebc8101346195001d53302804949b541e0460dfdfe005a8102681da9c79640faced43c06aadc06f0afb7169708de276b74235e028a814f89feb4
private def patch95 := 0x40a5fb8e03d6153d905823e02a8d8c4a00b8d4a97b1841b2e4c08b090a8536a82b88b16f416783808c03df35c1813778f06b01bc4763a8265c9cfb01a8cad89d046f7d237827d9c39e014453cc0208f671af8032c49dbd800139dd20013a68ade0996c31fe001f4bdde01484a35e8107a0e1c80ac21e1e404db5d3018003ce5004070e045c209c43deac04cf30b58860d41e2b416304e22418aafc0d400ff72ba202c592f36013b1673e40abe82151059009874090dcc82b81624b90ac0ad68a43300383cde5807e4de0e8240e6c1dc06f23638503a38ba5681ef3fd794213960f3c05a30a26f0d495243906bf1af20430c6058f8078e157690d5549e7f869ea5b5dc7628311f0179cdaaae02b294c7600c39e5f04044a324e81ae878487055f4842b01e49b1d501444e6c7607770e15b0ae8427c6010894df0c307a0a0f20ae66a90304943dd6480df4cb2e00c6894f301ae64dd51058e0220985eac3f11c14010ac6c36a090765056a3868e82b0a2a1a415108abf00830fe564086092b080522cbb1b015a8f19ba03d521a050151984a702063f067015d0b3a381b0c4503f14c858d108234054c2c05625b31209fec191800b61e3ea011d423a6409f574eca0ada00d80048c7640a00e8406b3455f0bc84414a274bab00ba99e7882b691758014b15b9680116fa6fb088d9968985fe4045a835eca099022c6c736e04791fd7b016dc923a01610241540a989707b00a5279e70663b6808013809a51a0ab4888830c8d71aa70205349a20001e22d221560e6af60c6f56d4781a1c357a40b8a2043609665eab105742367e01878cde50070e4eb5a003c157d112f016fcd820dbcd6d40caa0fc4a08dc79ad80563188b982b28de5900f0600b8a1a021c261106799262020b850cc073dd8889400db328aa011c98a610287109908097a4ca8e08eaea4fd00c189b3b81100c7ee011d51cd6a21951ce33057323452819d46f1282c8db7dc80af40d8030ca34ff3201ff9dac74221a638f61ada58c3f009a9866502053fd3c025d2453c616b70e59e010a0d3e400bf4be10c25225f94e0494f5acf043977abb85c1be28cc2376394560a56a3454106a78f8184a44bf23c72693d4d801ef2a185250b456ee064a2e48ac08b5aa65e09e402a6609ab9529f01d942b40815d02e8300908e3cec04ef5ea820246af887415c41c152298cd204103bf085a809b9b1abbc1520d02c40ada01ce002bc445bd828d1fd71801b660862055c8138204227d80102a189c6d824c25b9ca03672d03a00347f36802aa9d700008190573227ad00563025f910b080084c00202e4a142b206bb0e97314a56d44580cb4a5508023a1c5041720fc5f804416b90705ddba691422425e8e0023b2e85f048058927810eca134415ac6a83203692c42004f50732a027e1a288c04a90b746020513e57017b64ba882940a47c403a25d0de05f8fba6704f45b281045ecbb0dc468258102024f2e0330d662142b0052cbb08034b8d8b3c0a6a8611900a98e30a8401cb734426de01d541a06af4e00347789378276a8e6b051080de0203692950802fe8d86e066ab1b2484d9a2603c084ced58309ce3ffcd0216b917240fa9b1cba00fd2e073080796c5784f19f3e6415981d0c61a28a44b30b8d8666386b18e208c10b5ea80e126f281540c6c1916d82551b7a14151852afe089ac962c05650420c8030a8de1c241597e960a1e9117b005b8912c82910e378c007e5a8720a568e8d903368b20482b08ac198127196b0006108575e03ce8203002b00c002812353acb62a9a6a81b054c3444e027213292c0de61c9521668d06df0521488848220aa7a40118841dbe098ac906a036d7e2fc86513560d802b093f6823a070f9b0d2f372af01528eee3835544b9ee069a5535f0ccc1d3368289021800129d044c803faf52bf055b1702605c942535451b5c399409dca1182197200bd88232205aa813f5521c20304ccb3b006195a1d82aa0ef2b84aa1696740a9e4d0ba10d7397d1008287aecc01964236a095ac6d4002e48d03d00d749e16c14091632004f31f0de032c8907900b4801eb412f962b481096d7b28101f94e48023f36e1b402923eb7409549ca1a05490d08602a000652811bdb4a3e00512554c03878269c0453b5fc9014b0a92e2114c04bb0115a9346f095c16bde815385d10a0a066e9c411104c7bf811f255da83351253b601230fa4404ae63c67822f3842c8027a4ca1805bf164ec04825eaec00b14736bc151c8a8d2163f0d94b04f65304d086b43593400664f16835d255f6c008c926930539235d941520698a4037b1d57f034681ccd8033bc5b4413684fc7207ecef54f05450085286153ac24414307f38a05a27635d135c83a8881b09a9ce432cd83922062d04db6010e2fbcc826aa8a5a81199b69040a387f09f053e218260048c98194150c2e86801fd24cb80519420140a8225902826ec8a72c100eedad70d0e06ce1025f2f31e01219a285e05f8f623a02ef89269828c835670329d879821808f089005312986b01d9bf433410ec005b015e3081ab053d01056018344503c0fe5e506a094cc50520112451bf0213ae991c347c3daf2063c6374d01c265f8d81a03b48e813e50ea96005857b9903e17b01a062fb6b0e4229d79e8808a6b72160cd83bcf00247003a2001743ff4003df1e8c109d38690302909164e803664707805a30b58710ca8b6e785f33ce1e014e02d08602f71959109387d3480225a4d9d43300214841a6e0082203d37b40d015540681413311038809e0469d908fd9067901a1b62a180fc5d8a3a075cfb46902820bfbb863bb2b46413e4fea7e049a3677d04ca406ea0237b383fc0d5604256046b02a2a006491210012cc62278025866f2e081ee68fa04c750ca505f7a7fa9052f1621a00a582a48802468bc72020b92db501470bf1140a2e624cb0d2310c80823831953829a22d92e069702124037380a1081900e3d281478ad9301846e2c8903f607b7781b3c090ac0bddf43e80870dd0b303397511600a14168e40f185960c0a3c0210401dd81518825d114890146053246002a32b9103ca2977d024cae83ec23b63d97608eaa85e90181874f1028f92f060218e29b7206030a0db052603c3885df3c446c1458bc8e213a31b85800627e53986103880c003b6322d4175af742801798e837821cb692c40b5e1c0de26eeeb1e0038613790018e4144580960426e2001cd6af901168e869025a2c1000116da210e06f2f6165042e67ec401e83bd31012411cbf8037cd52ea22f1858448178c293101424ad2181488f764d034280e71848ac761940365df54807daea45401368e05f01f3bac1b8225626364000d1e00511ad8d41602870e34380d79ff04e04a8d92c00a1c247b801fb829b7c45fa3688609660162405171da2a81d633f8d006d9f44ae39b28c10604720f13b028b8cd1940c6588d6a037703a160182133c002740466bc4cece863405de9a70f05112422286869232bc09b6123141334d46e512cc12ba881ef37862c0a6e1c17601691b0c7042c65cc104293c2a500b91ff31e14665f7600cf539e37825fa5f46004aa331a21150f0a91025377b2e82721b251c23063594427a8cc609031581a5e04c24554a42e9ddba48045904dd40b8d7968585db130bc41251572620a0020d2a0486502d4825701e85c00a2360ac09f0610d902f082c6f826d94d6540ce1f5a840498f3245049954296865417b7ec11c97e97c0a1a2285102488788400d6c0c81812b94b91c07ccc560c029b810d0807783edf8117d8e06c00848036304c54c0080c762aacd84fc50cd3804c2bf6ec00fa896b5011e0c5d880121bf58c07e0dd13102437553586651f553c11e9778c205c6fa1ad008e890bd01812a2b946e11b7bf4096a251f7080c8c65000a01d0d8807e22220219045e62b0a1b7e504816e102cf009c91e654134ebff010cff20e0500f54404682931fd3be09cc1c569049a5445982690cb688013a143a207d8e106801455cb898162c084fc0cfc8be3002ed1015004b24b86d112f1b0d1013011d970067a886f101b0824ec025107c8200bb1f0b3006fe29701047d2331a022430f4004a09b251c09c2628fa01068b21d02771691f033bc5821e17c46f2ad03ee23d5d82432be1d0266dc1544076ae943701ee88634019fbe32e00e5dda93206ecd5210049b49aaa0183bf63804ec19bbee088ab956b04b8486410217a1492831f55d9ae1978529a50c774fec082462aa1a0089d625fe20610c596015d4b19c845e274cdc06662480209e41a8b603a27560385164350dc0b5d84d5608789121e03b872e58063e85a8b84e9944d0e23531146608cb7b92100d2c450dc0ad5a7d0004829371f039675a3981813bc6e80cdd4558403bafae00038e1fb750127c2a12c13b86d04206b0f28cd01277cd1400fe43236403062692e16deef8b802ef7a4c7009f265cc40a018d56a13eb0dc57007d89462003ec4e0f80b79f6a680640ad2b404815500780ac397a08ad9da143209b65949103f26849e865e8c16580fc408d5a099c6f42912cc43b8281afbc41dc53a823896144b09cbb035a54f4c86710c92fc2fbcedd080508cbe9e037c66b0802639c429c4b15deba807ce8767401c37bb06825b1f936401b5eb470051d04433005c88e0b05a7ab4a50138c5f8b00884ab19004dc2404300a5849d7c11b95a91a09a22ad3004176545d8021c3d3f40895645d821810d52e020e78b0d002fc4422c12f8f20c41098b2b0a04ab43a5681de38116822d1c7d1000dd0b15e020b852098143bf457411d5530600942269c700615e57b065998f54407c20d2720632f740b04e10d405000e2d3c102d69beb64078e1cabe008e8708112450157c40ea1923c2110f0fc8104b7012c181f731c5d0264e18164037d0acb803576b2f6024da400e00fa199a8009b427c59045423318008a42c47c26adcccbc022e46b55044759286026c8320c013544414e035cfb9d1033838f71026198d05411615f9040427068a5040a5deba0a3e0117dc0de5ce89602c4ece3f02688122a01e834a44c13387e8d204d4fbd550491268d781bd30089004fa17128068ae357c09898447508d142710411e9301ba06f2e600d039353f2c01888b4c0c0ed1b60ce098602101016069152013ebc86bc12d8ce86e08426b63b02ee7aa5e8236a7e2982eb048d7218f87398e036c5ed17025f0d33e004284169e08c42ce070ad30df888417c115a00ca1d522a14988870403b96bc230074b24af40485e6c0e1786d4c7902ff728d0800a8e5d3013005515608de9a44f03a26d63b8039c2912c0f35a484a08529bdb00c295c0418a3622653812acaa9f203c3034cf017b7c4e300bba9cbd8102d8093803860f73d098f0cfa0825b92901c084d57db0097a2e05502c43cd7701ffaf74600de4aed76088ea80c822f15594c825894d18c12c8a401016a8e602c04a119aa601543d44301254b0a88070a9167702056ed24025b8e919c10792e38804a6f2597045126cfc0d7f2e39b48da1c4802186e6a20002347d891825b82929c0db4a457e067a21ae00a8a7cc3801ab1d1ad00d98f4d4a01b62ab4302a251360006cc1d0ac0d1984c3409622a0c303ac2834c024a9ca1440f9d84a180964144c004212731880b1b09adc1150f9b3808dc9201d03375912c82170f38a006460711c195052c5b0393652c6015c839c246c21d893613f6abed103a445d2e81c0b5c43824ea069a60672e603404ab1125b8d41b897a04a1176d160508ed18800098301a06560c41141280ad814195a24c270b5b6e089022aa6620810b156172043089af7026f7c400020881490812ac22802189e984c801a55e35880c52d6b0c022daacf208769e8f1045d41c960086400450043d1c60e57bac38770c9c0027a8016c0d270111458be2013cfb574081d74b0c01532e99d40b59dc0b20944170980b3c70e38008db489e401e98bd48043ceed9800117c8c680073f84f00975ab45406e4d809f01ee7e0480191156b241188d1ace047ecca5810f880e0e820e0de8742a5da5c321064e462b0ae82737000924040180d25bc8720404fac120c9720622064795312406f5fa86e00467131b
private def patch99 := 0x24906dc140d396fe9206212884f0813477e302819de9a8007a719fa05d0e4b0c05712d6cd80f94d62405051f33ce07240ab8700d39c07c868133a2d02ffccae961a80881d004507151401294c62e00fe1ff3ae16f8e9abc04726792a00b2c1cb6805a66ba1609b4d9507058239a3c827036c16410e5dfbde065b2489700710bdf10abe1ed19814c03c4940836f3dfd0a019928186aa0c27f01061fc34011ac833c704856c5020170a3ce340d6a38a82253e2b3bc050b0953f017aca022c12b4a6db0113f3650d033390e7a011793af1810860d8ae095cc9a0505534f63a817ac4a898153946014006322e3b021b105e6019948c178081e015ae14573188001149a88882c28e449816300d2060b222f09a055628ce982403c631834a16c19805ff26810059207c018183aa6d900f6df0c300a7a4a6100c53790c18a2b3dd4802d9a35a1c0b062d91c0d0563c1d8690ad93b001ba6a9e011ef3641a0566226ce02c70032043620051de0036f4f14053f4f49006c29252d415d887a9e0ad480495055244aa0817cc961d81398615340536b436b012275f9401bb9eada01229c4b140b162a05004da2714e801ccd804005ee284fe17c30d439196899e4502533952200fba10a1c036c31fcb040c82e4804e2998efc0fbdf63a2181af69c908639aa0b85814804d41191405742b0e1cc3e087b9909580fcc5795c23a25ead20998102b00d850ba4082af21028c22e24cbe607e708c940c1766b4781ed4330805504b13b614629239923718be7102c1847274112df194a191ce74f30c834715a86ae16b5dc14794e2a408722fb20026c9429306aaa282a4100a0c07e09b817298048b00d730103997ed0020450fa00625125df01cf97e3680bd4c1384033e649900862e320b04124618301708bce741598e38f80457249990565140b382b4856558148cc1c0a0a2286deb001f6a1a986b598f19804462ccc00a8483d480096986798226b5b8701539140c005a3228d6025e94e228294082850125088d9c05cd155ce0568324318106c9265c04c240c1005111b9ca0498119678145b92be40f85e8be00116d9b4401c41a3df068a1d77e420525f21413e52ad0a0af98b4d2823812eb9c15c4711740688fd6460c1a762eb01d4c3734c3424e8420114b2060b01aa972388178b74bb814cc663da075c1ef59018e341da0ab988627815052011e05df1fcad03378c67a827898e928040a6085e01ef219f412399388e02b514d02c153cd925a069a0f379048565cf50261a9b85413ecf9c280938de0b404df638558201aebad4088e2845e06091e03c14833556001034289e05445442a0060913da8049a1f55f827caa75fc31bdbf2fa03345ebb304876d6b282772ac668418e5e19a194adb811053a49027829327f2881481469600aba67025032b1dfbe82030b6ca4145089c3002af08e9503af0a1a9812dc65780029a49b8414932551105601708d068ba8b4180a257f68009a89f9fe016b95e7a02b50cd0ac31215453216a6daec003a985e398135b4fc7433f95ba4c2ad0230a502517197d80c1c926641574bb06c10bad633f00f35afba02b381530014d0da30a07850844c0a963c5c302af90e38015804a200155d204e502f68e807017487fe2c147d410e607250e00c007e39fd681a521cd3803e884f74248326498041e679280274aa265411e149cd8094cd74380c0e752e51065c26a34147926a602245211cd2d3a4400209b2873d98148039be80a9077c0e04775e5128521c952dc154cc98ca00e603fbd03318a08c82299b4b581284e6d1005f835b8102032a5d202113d91f00bee358ea28fc8ce8b0d610fa06869717765827647575607cac9a8c0bb7802b084f6402a54137c0b4bc02312accc125e56bac001b1efe8c15802803c1580e5aca18d6531bf81b53b79580b0234a74065d0e17e02b422fc5026331c2a00f7da1cea07a4ee9ea04d15de9602a41ab1b8200d1c72a0a548a8c9050a3ace400781f6e78154006a40118d27943001418bdb00baca03cc154852a020a4494447006a95c2d807ec826e80245edda60517135d0023648bbc026a9d28c81455390f8063e92f450d334143080b14a60603560421240a9e408df054138011829892862020205d768071d071100b736a3550024befaec53357e1b80566f827900ec5cdaf805a4548a46e2c8d68e0a8657cf4153a3aa0200d64963b4027409764073507849047c6e22b0264a9f6cc32e43ccf61a428a8bb0aa28c0ac82a790209c00665386e0834dc9e60d0c1d8f5857945a35009d63628e09c0b685002329122906539989c4249e2dc0c1a864d4e3050c0eaf700f73e2a8c12b595838149b20492054f0422c028b980674006523f0e1a740354e010393e3e859f348afc3315808162944c85110544266440155c6c1442dec7968c12e52115b053d2846e828b85b71409644bf1e061647367099b92a1f80dc932e6c00d204d18098899dda00c893c0182199aeb4014b8d01ea15af178190220385c186a20eb254b1ed88b5812230e23b04f93bed780c0c930ec05d24a02204821ef8f0d123a6ac8a5ab0b1980672480b00932c7d17037c6d53a84dd9f1e1012644151401f9250d311ab7416e014f016dfc0591f354218f4d6076053c1007905e539a7b011eda994a0a622d538005b92672802ac904140ca1ee43407d6e0de5012d6cd8602961af0c0263dace1a1170b67530bfd78e5700ed9f7df404de471a404dae5ebc053526c62068e85e63c24c224c12053ceae9a0811255cf89bfc150e0144489b3e14331d4f10d1342c0c01534600cc1091d3890194010a78052e2fe1081d73b075c059a40244042d1e81e0301507918240b4314c0b8185de80529099da09bf86b07827b19f6c80ee9dab664694b72e303db6652685d1bfb11814b02d2461a426d48402fc886090500c7536434191710806721635010515f99f84d0be9a1c86562a38e02f71fcfd0aff84ab602860cb6880e4431e5e04911b841048b5c4ce064e94a98c11248357c0876c0a0b110a25dcb0a6da4260432411cc520a5e19ced14061d7768663ac8130335d0cb5a09a256e0c03bc3338301b61f4c6c2d7552dda090c87a400c1d73a4c864a9019bc13282e45c059d07daa0d06364a70075aefcf414285eb2e11711e1470c0371eb3018b42547832a929bc4022f210ae00279105006572ee0480b99406441992a413604e150629811346d078082da5dea023a7df7c03a978ebd814d26ace8258e2c35416650493a031874d27015f44b0540ea58151403691dc9801d68d686068d1940ac0ad1e2cac19dc2a1d3001e435bb04354841440e21fb9380a083c9880be944b6204ccbfe95c2d943ae6857c60defa050b2a0a381f903abc401c20949a19480be54015d8a0da81d521abac01fe410e40636fd1b604f941e678013c821ac02c23e9a4288476291150e3605881d7917c34073a1041a038a0938604ee2f2cc0435362be001c9fd4d40a007bca604ef1e2dc02282768f803063d96e46d1000a70d250dc32083845c6541210e548e054f100e509778ea07829186e1c0095624a6027521cb11046565a7c02432b06a42ca1ec3ae03160738701cf8a0b981c3b3c9880d6de537c18d6a89ee0c5d628b400c846f21023523b17c1a400847904a5440f18043c772d00a9e2014a1a3c2a46d0c5c61eb60493461548137d162122a224b0da019f7bf36826b2622940529bc5b201343478a11da24fbc0626142a5034509b0d804623c77009fb8c20086372e560804d8f6edc071af80cc02cc86a1702692682681290154781578f4a2204bf09b08027907965c2aece46860844db4e4030883c418a6ca413681069bf028286ecd56a04096ceb1867b1dc2a413fc402ba065d03c0a05063183104b0c6b1e02cddfe238286ed745a09e37534a81042cfc7046e954e6646630287d19dc6db64861b2cc7fc0dbdf68a00a0c2452014fe2e471862a32b3841265680e204e2e6e7b02f83659780bc43270c2de9e9a46065c50f2a0ad88348a00bbc640f80aea149a807d204adc045365e3a022a32b2601168ff48a09f465c200ae583c0604a24525040655e24ec05d00b343024288851023ea4c78804cca06ea49fc58c18036e7c409824fa466501154364fe0a141f43f029917da911b5a76b2c0d41f707e18d470a3a01c67bf2101a43ec30c3149918d2219f1885403937902001b9bda0d823722d9ce37dec99d704bf368cb0545ab5bec0eb947520099e19dad011247da581d5ba345004c222aa008667de5d0a6c75d2501c7290a881384cd9ee16190085d0b417d63c0872c4259c33ec5a94605e4fe53204c139cb5067b901290305daa92629fc1c80b0449299358106c420340e581ddee099287c8b016e7673c86561ac6dc076a2294602bcf0a670ce72b07501de30689c08b5df48419e61fce602c782a20023483794c27c1d6cce28de8e5e004de3187402358e99200bf1fb20a069c32b0e02cd25999027b05d138121d5594a26eef144a03027de8400b7b7aa9823a202bfa094e97cb4029e82c63854f950ce02f91bb8280304c76e4044e60c1484cab98a0c0c654fd8e105d130e104a24d836004a3cb96006ae2184a06f620af702878383d8a5e92b6504b84fe61802c4c46eb1bfb602e309fab6406011457d88603b30f005047b56e2e80683a2a0c321145a0a15764633102e33778a843e43f4ac11c8a5c3c00251347501818861d81d8b516c00d09c43aa093201def046a52ea801c53984b400b1bb5520692f4021006a830dd0655a3b1181350b718c01cf05db404e222604099a9c5bc84fd9ab80807eed580c02ad8141301ea9b1a801358b88e0066ccde4302e64c373026b0624940c2922dc4058af19bc04534c0e20009c470740cd49e602178870ea5044c36d1485f935607013302e29c0788d913204341573500043ad9a80171fabfc028cf5628039762f06812c8cfcfc31994e24a18cab042b00f587c51059b3906d827e9fdb4e0462dc27401ab7a10d8631207768136c700f20564e660f09d185a4281ad258ac412bd050b008963ce4512517b2e500ffc1b4140f9d76ba006b8e91240ca8404630207ab77340b05f917e14cb038850cb0108c501749dfbec522d271b202870715f01da84a4b86591e3184311120bb0072c9428902327a8ec01913cd2280a9dfd84a1580eb9ce04d21c8380030afbb9c067d87d9a10c506d75018b135a8061b15e908038610aa009a02dcb600d186c4301c0193b183104d943c09720c95b03e061cc98070c026e400c4606ae1714e4446007980ed7840143701410c8c44721628f3882049f340a880842ecb9c07d53161201d8ef238013985e23847542c38013286b960098652c751a3f798e800e5c210600e5dbf95a03748e71a046e50e288172ad2a6c1024ffc76073611ac6040f62c160086aa2c100da11cd44139ef85ca00886675e023823e5240fd80fd0e07ba9ea280123818bd0126a7abb80e5d67c5a124e4874a046a478af01c9b8207c0111605f4067eecc540b641976e805442c2bc0b2de8266012505d581127745268244a372300cd9cbab61470b76c5002a85a4d8150bc364c2cb1794b807a6b41e304ad01aac05c3b783f41158c5be615c2ec18002c8603400138bfb04c0e453dcc606f8e28690bae69a9901fb0579fc07ce0988a1622bea6104943e86a023ea025142a3da74a601e9090c204bb274000081b2bad44e954b47c028f0216002cb6e7028589abea140a69db35009427340801da3cb8f8024b5ea4000dd3be1a03010707301386b944823915170860f066e9401a7080d1022b790e000c2c1a1e011ac093d20820bb8eb012c7e8cf84c241a15812a44b26c1906725450018818a98174a80abc506d3138a18de9504001a800f9e007f1bdcc007fd91d2a037ed767002367f82d010cc020c4085e0011a04e8fb4140146131a0006384bd14091dd03e234a2cb676001f83e3680a7413328039e0e0e4096e23820029e0a18901f331d1e0052c63e7a145ef8d4604b602e3581e609aa304201a4d2631eee8e3010bc83638811c3f70301258ae230160ec0e460c8041438813ebda3f80da5c0098036ef19d404b11364181d632c51802b20c8880580f384302e7738b380074084c011ec70332026cfd96500417ccd7003f1a7cb40a15a148a195639c6601f5752f8023ea021140e24a6546030302c2f0c7a4102f00a5286bc002ea0a81e041cfdc6a049a1f487802d4160e00d6982bf608d28bcab000d2fd98004bc0e3802775ec30601f47e31a0aed73aa2017d148b8c0af905daa049cfa000032355934851b13dc54329c1a94e08fc7b45603193af5f8472c0f1387268671f406e0db40001937de9e825184c2f40d08a0d86153e42f00032011d6d824a9652200769fc86a09300f10d04a11e40f8926aeda4010a47242c0278e263404a11045482508db13011e868af20182fed2f03de520e381e0a4089c722841a8e1396dc639024d7c043801fbd27040a89e504e0686c7ddd046940e658082409138128c0e05e04a6f3d1d099f0e3950248138360025a019d608c08ac7404481feee00c5b8689811f475ab807d0bb4d803725b2fd864d09f2ec02da040f0003cdbe550c3e47c9a89b83464b850994c1300754cbc90
private def patch103 := 0x6c39485202dea22bba0022c538d03339109e0092c3eaf8135d0dd204792f72510463770e08139c2aa8415d048b700b184093904a87664c01f1ba49f414298829207a5140c3040e4f38a8004978f702be6214860a6e55e3000f99c65408b21d5f34163c20a5a09d4176ae12359944e8069cbd6fc0c261bc9005a4ff6b00d4c5325604e6009f5c105dcec9806e8ff25c04577f01482ca90902c0e2a2fa7e00eef4b2002af8a12400f38bdf4c14817d96000a9370ff03696e77402063bd8a03011fd378181ede67603718c8a782c60f03d0141d2ac380b2c1503a012d9ba2a817bc983d00b824ca48041600bce057f1c6a802bb9e815c142937bfe00072c1d8143b3c98982ac26407c02d606dca002d378030c607cc3612c08ae4f413bd154a20624e9edd031f9029682b91e82402eda2796a00cc4f7d5047e78a510004346da40115b3eb00351324ec08ee944f4029ea9f0e033e938c1602cb2162403259100881dd91dd8c133141c980b062a4f104aa0576b821d3fb070c5b6661980a82a28520c6e77e890a61b475a00cb93e6b820b73291b0c2e776e788f84b44d42c46440c00302dbb440ca065cf5026baab84028460357a0423235d1033f5cf98055949f21815f49c84e289e4a70e03ac87e8600664ce2a82a35c960a085ade23304a54d13e82bf10f0c012c40158c08f607af40d820c03301bdbda96c15ec9b01408f2e09a0018898a4b02bd8243b40146651c60990d786e0bac810ec82bc1490b8070c38f8a11852e561050e5d22d02992960dc3500feaf0062ef9285022a8eafc00534cc03015351c8160268f42fe0475553438243235aa40e3d955c808f8eb8690ac80cfd082779b49482baa44122090ebf633026c94a35028c95088004b9cfe40072069359015e52fc80a07be9570211507f6218b2f2c3d0325493af86183db49c085a5886604ca6e39f0309231c6007f4c50f01580aaa5c16ced5ad50b18409b704d113ceec097e4c23a037d2e0240c2d7d22f06b88f81b8148c08c2a16b0f4e6508348f10e81f822ec3829265193a075eff9c408a65edb91685a526d435bc808400401221ae02c761f9805c043c4a400b1ae6880ad8184e20b378cc43824a2ff8180f6df9b201a1672e0205294ea66867dae232847891672e19e220a5f02502b1d202ad8c45280f1d3761814a125cfb0a2419dd705aec532444e961a08e03b1056940b6988e7a86a9936504085248ab004a525ccd0d0d18d120649b703a80b663a214030d2a115039386869045a4af480358c329d0253ac6b2c039e62f68029c23712007144ef6806791490c140e2678c027cada1281295a4a3e087ef04cd04813235b8a673044c808209574e03e6287ad050c47cc780ec48f5a00cb07f6e6145266f9a0d0556e250a48372060276a2ac340a784798703a67fccb80c0c7d7241374244c815591e8e90029928ca8511c962f4001e194ec0ac00587504f2540ac8035af4d8c156c8685806931348904b30634a029a8496ac00ca403a80986c451500726af9a801bba9c040cfdbbd600529119e633794a59382ad09b2f003724dab82aa43c8f712e87cd31818f271cf40f320512003fd1e19903ce8141c8042cad1940fe5bc438003d13a3c08c140fcd066ba6077c0c1e2e93e022035bb1146a7182480db1bae685261a320e07e4fbc5403858525d86a41821f0027e0553a11c2f42d702c78baa6002dc499040a496b67603592413601636bb91866e27a6d010754a5540aa63842d01fd9282481eeb9482403c9e7da8014877b9d01e47e54c80dd16de781468d332e08d6e00b002905cf99043fca807814293f89e04a4e82d104a254cfe825ea9974c089216c640546ee2a4009894c088286a6a27c153c698a007a6fb90c14fb4ec91023e34e4f4551c93950179aed5d6052e3e40300b54726dc06f62cbd608d01bac6036d5857b00f0c911bc2ec44de6a039235ba0104176d7282a48a13300e820a084140e73b880ca556ced846b4647bc15247e0ec194221e8d01258891782419d9a1005b9616bc17c4d7a3a0304045b7815746b0001090bfdc81382dd70004155534b8404ca00e40b5a2e95202a52096b0282860f9808d8bde9c2e5a0a0e8081caea920a5a8c2b98171c582d403363cb4600dd19de005461924982552c36cc13d498bf818fe0f2aa0c855b0f400da4824cc3324bbc740a5e5f50312578f23704b349422405564b08408cc01ebe03148902900a046672c2015f156608a46f6b0135c51585029a98d114133872c861908d28ba05360e29602540ea9cc12891bc54260f1283b01499281a828e9425d804724a8f403cf1c95611b38bcdf013c439738010dace3205bf1211c09e69084601b2098d203500628500186c87341c2d7248c8195143d4c0e2a0789e1a544e11f01c79085482719da74c69e0acef209b0a8d0800d01b7d0016c385a9802b24a07c04e71555c0aa0890b4029e8b5090b474be274146a21f8a0225866fc05bb4142540ef9f70e60898de0d214930d1420a1bb863f4124d8e9d61a5c520be124a8e0358084c019ec3239583ba03dd04644015c11dcd04b9a12dec48f1846361648be2e4024b8dc3f0673a694581044bd5ba0a068d88a0b5b82c7681d2bec43813e8e8b000670fddba00c33f1c202532b36601179aa9f802c71899e0b1f5cd7581db848c7013c53210e04f4d3ee2001b82b2e029a8a508434ac701de01532051b114e9046b062e8f7aa8014d8566809fe461ad0415744530466373be00b747aec229da369e30d1a37810812e4632700a8a2917a084e846a5030886c2f82739fd60c0f85e501e0860322cc01ca7695702898675c00fb486de80a484f0ac04d552a5481af14dcc80afc0b6d005a012b6404f04a81902970a20b800e243874028b0265700129066289b3b44a0800a03572e1a4e40c9c088f6f1780133c4f4c010e44c58603525db820d231cc738006286d7813593226423e91a0fd01e9852fe005bc348480cf1f63560444fc24f0c2e620f88021482288130c0b450018845790041b5fb0f827604c75c32817619e030f0762704386e8588239108a180a9df8c2a0a424d0510b7080613892d45c17c0cfdd4c480a304e4ee0bc676ca7802f36dbc80ef98e4b80992a68aa024f8b817001547348c2b721c878085edc4d40d0d35c300100c670a020523f08c03530522500fd8f05b8081477304035d6268204a716075014286cf781690e1d6005e0c4ef8000f1f40b01ea8d03701ef3ba0882f39c037e02b71d07f044206d5782841973600c15f9370045cde6bd1bcd25f7a01e5121bd813bc9db20040a4e373029588a1881f8aee91008062d1d20866cf56f02da8527b05f9311884100c68daa134c00f8101ed86ad8865614a8700605c6d82015d1a91a00158d887014444423c293a1bad613ff07de201e48c40d868b8502e80bca04adc08d45f668001c8aac40028210da813248d3d417943faf20a915bf7e868b03c2c0132d3a83809fa259620d151c40781e6b198dc4500cdeea18cc08a8008cd8cc8a823f2ed4482d6069e4a0936b28b500a68ce7f013544036c0f29db01a13e7158c5021d56d9000ac4662a412cd489a8116d109b20262800f5026e2272b86e7056e0c0994621b8084f8d850068306b4242b420ea1009d45b150026a836c982848943542f68e0d8e17b8a3681049b5823a055732bafc019e2c28a0866d4455041e5371b08ba04ede41370d9a9c07e034ad002be3a39a815cc2a18813542f37802f8e7a9f033e62748025d0197d82eb11cd7e0a0c024cc14d3268d206592890340e8c6cdf2085c2dea001a8888a902848241dc11b5820261522bfedd00638be78023dadd3cc009474ef609f20a129017e341b301871f8c500538866e8059ebd2cf04216b04b861b2d6748102540ca60457100d002e26bf3c8184c0a01c02760cbf60702f3ca802a22bfa2043701bdec03262d1e2055d0355c0afa8184e050144a0a005261239e188004a8c012d87ac2802908bde820692d69409d02e15e04f0080a0067396647c066c27ee018725fe7a03fb6e853812243c0c80c846564e0886c90cd013b8b4078217b274c013285236c13bf108fd00e675947006f0a1dd412ec793a009f83b0320cd8236ba82362ed2a0052d7761818fab489a04411a140027b11f23811292fc1604cf0c45404db37274826a9be4300d5dec1a804250d11603c36b4d7855fc190d82a7a11030209b164760bd371e1104dd42c5dc023d456680009150d604341974301d82cc9802c5dcebf008fa11e38182d759448093c3d56c004c90eda09868749b02128781108f543e2e024e968e260590ed604048a51293011ec006e01378d708e05f6ba2b31cbf378ae824d02481813a43d22a0626fc4c502362e9a502302208000a6e0e88609846dd5103317d02480549c1d6c0f2127d1403950e50004c2346ac827493a1f431fd5c8e001fe0376c016e7533a81d1871b94018e02bf8111ebc30403b262d05801d3e68bc0e390857c09b067444039a74c2b881c410764333412ae028eca512f04d92cc65051231eb182d1dea01c005afaa23013288e328137bf465c2c8c2262c040e1c75402b68161700414463640999f536e1920479f004d4158a0844037ea8812e07db3408a2bc43f04525a49081584082b0007970e0a1896b98f703190038b8030bad9c4023a24834086ac30be00e580af089c2b8f5400b784d64e198676c82032a7b637805bb0dbb02c407862a02b055b5721e12afa602651bf03013942112007a2dd0790b6217b7b82118089f032fcf001616e2ec09c04a1482360c1ebac9a832a099b42093e7f543042b45d0f021d01298c07da0fa1c17ac7928b09bc65162016abf60482d6db4bac17e64aa9600c486e82025e9d90ac0fe11cc9c1562c22a00b832276e0163bf811013781a84405a6af2be122d66f510048c116ac11a95395809b2090b303397903a026d89d14c069c2d6a62362053520cb51a8bb01e9b2a6280d3dceaae02aaf8a000c824da5d802e4285280c884ee0c02fe12b5413177aa2300d7b7a9f03360258ea058eba6a404a32e8bb82269a38604b60d9e0e0146d06bd0bfd0a34706182fb1bc09b99253011608f32d00ff061ac0070c333200e5dbca32095a724ec04a5152cd81ac33d8100c90b65ea0113091470028852960012b29b2c135404866010e54f500c0f5fa9f0161246ba453485800a0792d68d100a56815c00381bad0c08a9b3cd816f45f6c9145a54074882fc350188d65d587c11110bcd10c282792780b63bb8b0113962050087c0c6450c29596a681f51cb9ac03c5ec40e07869e644044559a2a82658cb14027920c942046ce263c03b56d22f8022c2a39c01f128e4008e095d12025e80437026013b1400da18dc1404e2ff459102d85c0f0a5c16f0cc2b65e99da1424f55bf143411321859b3b3168122cf226a18b238e0d0c784409c816ebbd55411889dbe2098c0940a0c30466ed862c29c04c11315884407fcc6c1010690dda70123bbd74c0a39f7138027818b490c5c4ce9400ee4112c8119540030039d0152f015e84040022f24d53006e60c0980294bfecb0473148ee81cdb2e67840121313c05a8ec97503cd68a2485d835c2040cb9cea4408be64dd0022480a2101e12a085007c2029d803e68ab0a0458512470051879d240e706f564126c0534500748480c01bfb316d429596a56a1630e416c048f35490823898468892e8108f21672e1d450b4e72c1488d2bcf7401188c7b7207daba95b026a744ed0204ac158c0b7dbabb800f30749103e840f1c022d8667c805f57558e04f4a6ec20bb657efa821487c8d8321cafac400ccff575035d6d4a5865a8150c0121cee99e1454c1a9803da4a50d82541430604f500cd060550f192103010db78809dbd17502d65c4000164216ee5022979ac480894094382f4984a7406b6cc5c504214eac282189947f4064a058aa027301515023b7e21280a0124cd008a1fa0aa0782cc4b3003f82a4e040104dcfc0f5158b941347010b6018a8086a09113ed3600319f4b2e08661761b044c0a0fb00e1bf83e40cdc0edae090c3b565037e6ba6f825380f2c02ed90849e087e761b5096d80e02049c2e5b0012842d19228b2910ad03523335700093b77f430c021c260820b1cb20aab78a540036bf950c2e31aa0d2088e968eb01424518300f0bf132c11a8b92ee25b0c6e330c6a350aa82168ed8342d2dbf0600284273300284706eb002ec092b010e500b2e043efa04c04403ecc48a4e86627c031a0296207a02aa6d040c58e360981ab29a009c8e85d808f27189a0c803660e01f2aad61411f8dd82c03b6da2370c6938c8e81d69849bc11390726e0572eb509
private def patch107 := 0xe923681c0b146b4c404c450d3d80b24d453033adb29081aae9a9230541596008276b0a6f809125e29c01766bfd71d266023e8033cb27c80b421d4d0098ae506604ed055570147c8f74c02a621d7201be0dfe304427deb3027f30e5e016702589408b6a72d1043f7fe8d84f337fd18266a6d91238c67030805482b7030228a97b64127ddb8d61702fa26f057e3029801b147a3bc039e7185810c710ab613b68b83a81b10cae440a05956b003c334c51018795ee585e6adcc30154070c002ab8539ce012f9a696069a8b88e8105a1113e09a0726a2043b804788261902b28163c9b8d602652362f04ea5a2f902b12432980a1610d301a3ebe07b098d7bf830018ba7ce410420f1ae0ada84891048d6ccf201a9c4677814f15b08e0403314f0053a572158267b276cc08802e7940b121ad0903bb88e8784a44a17c41012140dc0aec6acf9206d77594899db6fbd8002661b08188e0e72705872983985b042187015b42133616c8f0e9b02c47896e8012b5fd7407f2284e00aec6ccc9011c9ae35058f0dde681604b70e404d725d970828225eb0632bc84cc341930c020a849d50c047378482028ea107fc13384856a0a909ccc601887a78305d2c5517c0bb46e7460b0c19cda02b391eb3827e87e9e8071634c9009c60ca9b045108f8c82c113509c1219bfb3a149d2d8300cda31f4502b58b75dc1145f190208a6aeeac013f99e0182612989042871f4db01ac67b4b405762f63c809fc8784c052ddbe2e07251545c0b079066f0255b4767c0515f9dca3a80759a3052f300fb84eeb6ace815ec891380872a7ac8084c95ece8aa9a222ec1584c227c0af2274e0050e5d02f02a21df60015e87f0e61afa2fc46026d94e4a00924c8230133d0bcc6096edbc5302bb92e260111ca747c019a6023a15191421b05790e853028c2b93a8121192c1800433245800cf964b58265b2c50807887d7760229310790550422500144a30e1c272e5c88607beefe1305521d0cb827f0ef94c158483a8824752a83105770ce1581d140573c1031a2ce800e7229f60a4994c400017076f2415c87e8580561248630d1e55a0280689faec014595f81216fef0e5e046b67b04022f002be4313d754ee2adc47c1d031364f878220151c081584a91fa0a124ba3202a06b9888090cbb30414cc663c618dae90ea00e8613b40433cc118811dca45b0076ef0a29043763d310515b99bfc359c5e9ea1a42a00f0049369ec3805845e91c470dcae2008ba842c7009397e260d28b46cac15a0809700640fb25c033369b7402b709d0f8092650028097cd209808cf932d585abbbd9d400e90475409c8a01e004fb564ab80b1cb71dc025cdff6610bca338f04e440b1606a704d62405b248b5803aef56d80417705088e6dae75a002e253ac807710a43803c961b6001edc1031014b0afb90027f2dc0309219702502af1532cc230e5c926121929d4d04f55d204006f05befc404d53f0809d4ab18c108f94ab1022dba24502e5df9bbc0a5893cc8055e0168782511eca1000622d48001b6fbecc09356ad9c00428b7ef410fd67d061214cff4511581b1db81ceb6ba3422e066f7628e84a6ce049a03b5a025c33b2d80f0a0c8e80a882bd800b4c5a189840c045ef00c1e2fa06015f1ddf30aff8d40d86a398e42404ce5780e12312853d024d9261681ac3c89403570479921a0c9d54b02d68e067812fc8f06c14d4eda4a03751d5ca0bac3359b02859ef6fc01aa2748a095cccd02050e5203d01e90dacc806ee4e1e20a7e33177054717ea9806f42b9dc0f55fe204132f1a9eb03df8001d825026b8f81155ce1be0a8812d600b7586a4f81e7933cb00fac3864a021f27d2309d39268c02742de0c40a9cbbf060350cd33609b3932778282a9b1541019f083c13772745405522320481cac1c3ac15349995a097ac7c75053b27ea38aa008b558121c37d660862ef00304245ff300595ba79f806c643ab205e01bb79055312e1b8178c5f21000864ba881836d421604b460a9e00cdbc7b301420493f203589b7760462710078273aa748c132521bf20a348f873030e8a435800092fea403962fbfa0a9e10c2c0147151d4068391978c0eca0410438daddc2210af6599d0255812a0833fd440541a0e2a1ed05363623401dd3f841c0ffc13e1807aa5ef1404ca532ce00e92f5d0803da4d972016325d04042655f42816143d688073e478e61a66521240504394d205d7bfe3cc04e24d080007a58ba20aa92e5bb06a092824807b4087360a9201c6401fb773600045a2fe1c083e3e21a0a901945204e1357008241b531b00485f853e05b017b75021c894ee028aa2c224040a4c122047703e470d4400057812ac781a001e629c121726fe15702438e288002f4855781508628d805b10cd9613cf6b5200642ab380011dda81c8097eb88ed0511156d882622b056813f91ba3628b67ba9301bf8f88d027fa5720c04fa2fb8e093ec3ceb0302874858275a7c37414c89219009ce939580d2f2ba3d029685c49c037e37b260446e9eb709578fc938076071e781488dc80a02ae53f9301b78becd80a6259db80b1e298580a6c38873049347f13823535a1640382470c209cc20205018b898ef80e2b33c506c9dba51209ea9845800be90c7d84fe352be8038de656603851a95a0b566f134859cc291640c0a1d166196e4be3e05004662f027ca303ac0c6a151ee0a681901501bf8bac4014b45339010198347a14fb1708c04de4f27301b9bff41c209cfb7000a34610e004b05cc1f01ae335a585319382da0a5e01c3305173602680fd9a4dd812717c19809f28c03304632bf478008956e38139cc536c0748ac2ba026a81106827421d5080f05dfa9201e72047000f90c5c985404454e40a89f544a198ca70ef02566337f011e95cdc80c0471ea2098c9597b10198d2b80a7424536406ad33eae08fe9321b0a4788ab50103c5f4300955ae5a405941875f0207343b8027096b7045444d10320a483184705221e2088249aff09c20863c9b208f6c7c770cc7348f1029186f15c10fc07d6609f280c8904c4526690061c625b42cd6081b005a90dc5008015fd94826428c2942de9f817e078ec1e5b04722473b061f32f5f809ee2610e033e27f830c2e2fb54811dc276fc0a2e211d209200de5c0055001c68011254d80046a3a8d2042ebff0b01b46e36a053844d1900cf60700015fb0948302016e364027f1d706c0c56012be06362e740012818fc3018139494831a90bc7a09e47450d046b63e66011dc4a45806d983e2201fd1b4e802ff0b5a4022734131804e625b3214d06235b04e74443d00fbc5e1080e15015e40060cb30b02bf85e6d8665a683144bf210116021d0c1e9092d89ec301debc21ec1331378d01936696190c8c5e01e06708d76d812356f9ca158cf62090ab92f1a5064da487041400a621801850e1d41a6e88a10814d43828c25b912eb414c0b4b0800e7882d800cdc621b403aa3514402f6ede8f04ee3c250066ca14408221a2aace003313d8100938da140036c6343410e13e4660a1c1c4a60beb72e3f01c4ae2a302d4df993007644b6f204aa4b0b7826b19c6080ba60f090161874b21035e7b69905a610ec8008aa2513602669bf470c036fc41811244636c068628238140314425049a3b4f682838ed1a013e4bd12c09cc7bc150490544a0802bb74b3801d5046c005b637b4200df87cd00433be3978279c846d41454c4aea0b4b2f38980f6c2f6141208fdc0008fcad94d044b64e4f8192ba080408821131a09fc49c2b0cf23201d00dd3cd96808a61f9a209ce1fd6b028a5717e0219319584072c41ed809602b1f70b8d5cb3b81da82fbb40192308c8229916c3304dd2beaa05b037a8042de4d6de419d868044040b4453a88b6998d880d11d1ba407e8c55dc0bb97426a021fb2f06c22bdbed7404cb02d9502d18245d02739a70cc13f837876047695f27040e2b54f0213acf76c2c10ffe161229144e004cf204c5025a0f175011f486c60101c2877301ed8649d00fcc334a409dc5869a035711cc70b29792c20651a71370070c9febe194e9e0470c4b2d72f00964540740f88bf56a093c90d5704885586200f442f5180a960e0ae09b44d9400b5553d58826981c60451ccb744e08c6bbc57017e89820060c0bda6c007a2b008189652e5e01bc5e57c007b4530a40f59c301213b4e3686037077a7c00abc4736c50799820e09868408904c1114d40066364afc034a2880a14630655922907a0f481e99efa7c11097a26016fceb90d00107c51c81b2bca0e004e0ff69404a9080f2090d6eb5606521826e407bdcc4e029a26f0a902f67f04c0187071c800dd1acbec0376b330300ff72f46024aa524c433b8288a6083cc59410a63808b90015900d9c10b9920cc018d07dad0cd62d475027094b1846c315757e07eec01c30c865322d04b73c99082b1e02872053703c9f04e719e2d82659b828029ddcbc7c13068e73304bd3f63685a52cba344f01943a409ce1fc4302378465605b782ebd030ad8e8a809ce0403913ed6988386302a94dc05a5fb3d818c042633040f65c7400ff3d780c12ad1785e08b8a297c013e85e9b817f3eb148093407e8a08c66de0702e82cd8b0099211cf410c838cda13610953401ad81eca02710a00c003d5e647a074ed31ab01757fee681be3aa1cc245a1e95604fb03c9504da01271842daf9bc8537c528c403b2ff1b3039772e3980b9922d501234df35000c8d66b4045958a68019f0b2bfc0a9dff94603230b8d2009286688012e3ab86001087aeb6191e9648b003773d380d7fbbb5e80d1133d64077adc89d04cf1fe6981bfb8f44c11e8fab4200bd02db204d02383a01b3b8f52c12986933201ed04d891a664e97986120eb98c13505707c09aa22c05000782cc2001b003d640985fda48081ec7c03048246e900111c16110208a171dc03beeea1804d10e8030228ac01840cf8115ea2910425c704a6270b400f4bc381032600fb60075e1bebb04cb1ba2401c6009b38040e1784e08f4998880095838a58132bef4f4130c8f92e00f45534a034f6fcc001a13985040989fc1f4080cc50b402467410885223ff39c2a2d06dfa201eff9aa1440462e282601171300b8deb84e00190a89c04083592484a4359a3411214128641150a44000df84e058535bf71f80c9c85dd80722c9db902477fe35824796d5a04142109b212c1068ba091583c608033092d28127ce38160716d7d2f03c267483825914911012b8b30ae03a8f999202fd7840980f6c0a0f8274d9cd18082cba498025e7e62d81d2a4c968701166ac222329e30204142a52001fc88c9a805b20521608cc920e604a231c1d800041c2c40e4d72bf0096e0007302d4754b486471754f412dc2f83621ff068600a252b38e82558073bc0ba5df92200c89ef00043f4fe8d82598571303148013f401ab01d34093582a0d81a12959bc0f7d8f8060110a5ef408238341684d6b888dc021e06224086629e1f0b726ec1880f9880cac021e0c0600296ffd2f03876ca1c00a2c0f0f423ade6bb408ac8c92a04aa0624d81bb36c22032907216c020af75b000046734a00f49e2c2c03de080b208988c14202de77020022593f75c11749bb6a05344230103c4558eb01203e6038293c1ee2a01d211b3603b666410812dbc25642fd972984072ec696e0c82380318217904818082defa2e1920554ad0219788bf01373917184a81b1bec26523bece04971387080e7b269f00ae5df07014c6f54a408517bcca024a9290203194daa86073c3ae8c
private def patch111 := 0x15d1190f62ac26c9b801778755e8298af012007666922002bc4e3dc003d9d23482c489858432bc695d2041d2ed7e00ba9cc52012c4be4980aa247b840b3a2685304451239a82c499533c09e5e85f00b086e4c200ed421e408f3ae4e28100cf0e7605792a5080b6b7f931058348c54034059b88607010363600727479f826eb6b0c04840eb77a0b1c4b4b5037b890da09b28b8e3811adeba1005b00dfb2032a6779082c417e0d805524c4200b2a0c47501f699c2f828f2238200d5dc55b600fc257dd0d5b156ee805620bf10062a59b54042f304fb057a2f68d02c20a84a806b521f6007ff094d4010483f6702c78aa1880e10c16e8086a2bf300537560580a800809fc29ee5a8c0133d3443e04e768a6286371a5bd801266c93a1aa294cec013b8535e0026cb46dc13419b2fe01f4ea72e050523b3582b0230008082a39c5234191ae3700de69bb082762fe628101590d68097a7da98058008a8a0095176f2c4389bfe8a0a7c87d8e00c17d57d0483cc254c11d5de9e608e81ab0004941b97202c01381f00ed62507401173540d03917135686c20b42a4000622d2e07ef074e10066944ef054aca807815dc32a6a14592e019056c052b5010d208e9815d8aa98604cf2b48408029a21b865cb760d075c0d4004091abaa4a15124fcd50694a9845801c8197a400991a658051a061210237bbd34434e021c0e0afc3e8650ce05030c01bac5a36c090a589003974da0d71aae20dd3020b3848e80efe0d30801dae4f30014b4fdce02bf89a1a435c4c30a6038d30056003d99a4182b610d4c80faa11802212b1865e037a826fa021f3e81441598de13c091c76abd057e0c00c01a1b55bb415acd08560ab23e18d04bb61ce3001bc8186c14912830c0146e2b32017c77d828099a8ee50142961a52070d134ac052531ef8024c3862c8036e628a815db149cb082b0c1e50121bbbba015c86b9580acc63c5002ac8acf700dd0a1ef835d82306e0033156630cfc5ea2582b88113440c122bb3805128d7830550234c282b119c1a01578c41da0aa443d7b04704ed4b815d4636d0359ca993a00292f0f404dc5e6b3014587de902488a477a1ae00889b01346dd9a868a1c57c4261250ade006ec636305620409902b215c1b40c5a3809c09c8c481f046f710aa846c4a261430d5d1354029d2e4520a4b8931400494986c0346c9040815e91a92f14b962cc101debf969009ae1ac7a00652dcec0427724ef019b8adde401e65c1aa0892f109503d26bf3d804ecb82e414c1279540ad423c390b5674f43828993f8205065d9b540128dc73001ac95c2989903f391c0e591366005e2daae503dc7112002a20e562094b92905601752bd0503630b7b4028a29b13032e5a18460aaa1913a05572487b80cb47f718027c5c778005300ab8051e358df02802376e81318d04cc04ec4479904784f33a05c83b391054ccd42dc04572645c0ad98e64982892714401480eab281956d20a612c261d9002ac8663c00c1ccc6de00612c8380d48358578206393790043e5693209fe9f551150b52650062a3a8154050655840037d270e601f281741826da058540f69ff9680012a777c09769465980c9327cfc2671c460e19f87e9d204f13050c027f2953f404ce5403201b32a485045870c998e75abf3d8549c1b37a012a5dbaa04fe48ac28095ca42bc1540529c8080aea1ac0b4c5139080404a72e8309ccb5d607f4f987113c580c4e859c9dbd3c00c562ed60aa237896029e85d0082493571dc1228e7d1418d2152cc00eb93099825c2c36c8109d8ec821a843453302938cca50100c8843014ad01950089a876ac052e3f04d816246c17c27c2498020a885a098084e94c12869d0a9568003496f5615611c01b0c2753b4b017195ddc432dd8b974085cee02c0cd135f17806c116ea8136c40c8e097cbe915055001e2c01de3998682f85cfbc61216e3b000a088c0dd819727ec9c04be37b900792fe4b4043258139821b9f4b0414f4552520a94174a60b19898100659b1b07404ca41ae6039aed2cf029127fc001424741602e81d9c0a09c4b088502c08c25f0261a417dc1464eea7805e90c98c08f16d78901f5a18b9c056e3339403af224bc04f94b2968189c413dc4a96340ec07e67eee805011e2f2018fc412ac267572e902a0c9783e0c915dad40195c3e0f03494f007e073e8b70405411121e8616ba3188020e4720c2858e9040022c8e47c829a02245014c0bb0f6007d235040d2227aa506581a290c0681fecec14327db74014391c43007f427920062a4412c00ff234e90b7926d9a819cc2c2d8298149688050b1943c033484492851ac6945834e85a82408da20aa80d0141e9584dc3baae00e46028d606590b8c70532216590a950dc474302d29d5a1a444ad2e03de62d3001ecbd526c14e01a8180a3e5911225370b8208a8a0266180e4c08e58038057f88091151faf858b842d5c0af10169e0a56420d404c85882086988472dc345056aea1a3e60cbd02207cf34018ac016d033f8cc2fc1a28539440cc755a7801c3bc86d04b99e2c8a18e20be9709d58ec448273a5d384121d9286a2a2c4bd380931205c881b3acab4813d522878065e2d349050a3d64c806646a5e00d89e3bb803471e81405083f222025ba2876401a225bc416370ac3d052d0680581d73e22982e51f69aa26aaf69b9052916a318217b585b031d139c3009ea8cc500234898b18216809b244bf1f4bd60435072000d1329e8281d2b907a051f104c7e1792f2ca309ff7ff1d016f43a0d40cb04668807cc0c6f40b6e74efc828e93e11028d5ebcc41507045de0c443bf44025d275598130c30c36050cf424e0468435260163c3a2f4334517ace09ea814bc03db27576826d8fe77009961eaae09705121408ab2bfc282828795a4540043af61810e0925034e8122380e146a1d81460079e413603a3800c4d6a0468178249c780a06211f0117094f5f014246db0866c23f41c1420d0868021aa93450225103ba0195c014dc14604316e2a381440203de7620980758c1e1c116518c880a2e0d4ad03b67904601bf301a2c007e30a9e035519c49027d8826a822a34003011dd5a354177659af1021a233b7028596118c13385c3ce03fc57b6c002b5fb9080ca08bdf834487c8d625c62234c021c5b98982691c064805edf0cc613b20d7780377744e8024a1288e80715d054006faf981204514e31082302bd710010d10ec6353f01db605092884281f9b8c3b80d25e535407f00dad509f88aa5c00cb45f318039196606143314c5302cd814ba828702e2d4444e3411c0846d74e408ce8171484952ecc740809e3cc40730872d800cd45bad8088b5bb80141c8a0f403d2c0f0009ce66d73818ca19c341390e39f8097e9b03e0c065fcfb010a4482e021ed7064207a42fae000728b689824921f73c2c6cb3e4a00e7174f115020546700fe012da42ec4c3dbe19f058450048c5786b8174a39c340d3ce0e06185224e9f04b24e2580261250014001a2e99604c90b10b00108b4768143bba8d0089e122ee154d098470b0180c558233afa25012394fa30050d0a0d201698aa43803b45e1641380eb06408aa3da6a095e6e55d007045636c0c360088a06f42830404964e2a502392736c813e8780b81998175ab0cc04800e81af3807b80c1e0089612e314862016f86cb809bf2fa99c3199721da09125d60c02c08226f01b6bcd27c4bfd1b5fa01146bf610396411638413b2abb80a9e0c17618cca698c011a8a6128146100d1009517bdbc0236d86c301887cd138243a8150c0c357c542075c7b6bd006454594826b0eb58072c0c3b4c0856cb8b60b755155302790c019c0f582c594022d0d56c14e80168686721710ec016c946d208226be8004974f46a027682d34c325d4290009d43f0a002908324f027393a1680c256257407ba8d27f02ec5216e01033ed7b0063608b7a09de1606c0c6d1a51b80b1825d940f49b3a6609020221f0908866ae05c1b4280c01b6268ee0814b89cf049a24af00090c490f40bf80f646056cd7a6900e1061b401e436651c0134bd6b801247bf4c02231aba6815337894407541b6b0033ceda5013fe68c6900214462702f109ad7a04a1080480c6e57a03059d8c2c1c058e00bae02e00a75e13657627f026818628406d20dad8067af442d0cad44043863c29b2fc2c41f18d206f2dc5a9019277f1f8238a6b58010f4494c0191e681b90901826d6026b07042009d84ae7618b6ab53004ca024a680d9121d40267e0b2ee01471046f046e52487024990175c4bcd8350e22a296b2504dd0920200ff335ab401661f10c0482b9ad0142c5bea706698423cc09e20681c07c2d40d8029461951820e08e9dc0c79e895601470f46100b683abe08801e4d042371ff3a819ac09cc7028a80e1202621842400e09cb19a010d035ac02fb702fb86609613c00ab54c5aa08d8296100cd6100118477b41ae022c45feae01be63749031e762a781dc2679800f018738c000ee06830cb7252970198b856ac0bedd6b1211290d43904ab3ca0280f3845d140f45ab1141994264d1039a11964052907ccd02985ff9c621b50794204c42385a0200b261881225238c011c90c40c02497deb0002242b3b80dd5ad34605b4f195503c9674a389711dbbd00f49a7936124f0ac9a04c91d22a8152bf21402e85684480730496be04cc12e020612ad1500025a149da156abc299003e85a62025704158806a94b5f8199602c1d0468508488464c2b2ac32251d876075858aa700a483a9501613e12982aa5e031e01eec06d304b42de4601e6b4d01c32acd58b4043302891048e4381b02559952b400949ee8e127efd5a601b882e490208ae847031acef33001fa0374b03520197001f1b321201248f798e02710116d043a43ae8006941748c2c85db81608f488cfd04b901a6e01d82fd718026e1209608fa8a8b904903f40885ba38401c12d81c1aa10043d74504b323444809581ad100752060ee0812bd8a8040b27526858d3b11642d01cd93a1802c0c2c087f81a9b0227a8e11810a0fabdc021b0680c0ca52cc1985123e450c2f4c97cf408969b50903516f48f8016c1a1ac0d01a0b9807e26264d0c215962905273e33e4002a0a96c07febe01c0a5e7cc5482349b55ec293d954dc08b6968a409778067e85e33095582512088580280fd16403776a89e8127b7a85408f16fd4c00d40e73e02d57746e0194b963281248d385e1736356a0005a7bcdc16550152102fc97e8fa172cd4c9203b501348822fa303c00751f9218853428f08022b31587818837b5e01048fb3ea05c072ad70c764063182211ef6880441d2c2c08de005ab020c6bd22825308a1140a8957d3802baf858501386095684a5b449f00cb01bdac007f03c4809e77da7b0a1d28a1c00b15de91e163ce250e02355855701d9308578019956dbe04bef154504434e83084f4bf31dc10608dc40024c1e731008539d8e044016cca432701898209344080b013f203958487c060d40b49c132218d2059a1047c108b404b0bd763006ac0c64e265464abb00947fe760a4b112038034e0097e0688de482
private def patch115 := 0x146954b941841094bc052f5e63c819d02ee8c0ff20b334116726a2f036b8352002970a795475e0dfa8206e5161a304db6ee3086cd89424000fa711ce140e07bd4042f7c4dd81c54712a401da730a617af128bd00f69c06581f14136f816281d28619b68ee760506039450562272e241595278fe0ab8669bb047879a8c02992d72b813ed3a44c18a2f459202f091cb38293a7c6ec15e0fa8f4077b10d4c0aa014bde02c20bf52807161a55c19d263691052b3cb08068e2f93400f1a279360a74735f7017a9b238804ab9cd042a9231c4200b534545056e42c258289b0f090163c878a207a8e029a041f7f8b3897ac9d00015e8e48d419748d29301e69868b8669830ae014f53929e04932fc3c03866ef660e04156cfc15c0ae2ae09c2d18fc01007c78202c10b945c15113aa0816eb1b41d05653a09882154091680c9a1147a0956d4da903bb8749b01114bd2f401491777218a2fa04a0c8775c75818748932015c833ad00abc30db10462712ed84854d31ac2be9f453c239eaf38a05464ee49826ab265f036142a9820afe5207009939963b014d3d1b5414504aca805008f392090a0a7e9811c092efc031a6799609847e68b0b736b96e06373c804801466907e0aac8b0a005771be8888d64b05ac0f0df141e019513682091698295813a48a65c00666804a09b6badb90557298c882499ebae41085e3378091cc0a2f0d711669700fc96eee007ac267820249241f013c8832b4802abffb6c35d89f85c0ac278849046676c8a85bec2a6bc12f46055e04bd288f203af85e9886bb118148087d9de880822ed5e808c27e7708551892e98044174ef40aa2868380ccd5f2d6005acb752c15cc9188805acf7aa0145e2857a02a6a230ac046e57ac230b8717b911855d1b9024407eb6c05aa5ba000924d698a034b8a89b0241998b20087d496fa1ae23e042022495625012545e8243390a3cd2039d16e35036d880a781db3a2964304deaaf809a6bb9920cee61009825bb5b124133977b3a05851f923009d8873b85c11ded3806f83177609e677a28039a8608f02191edbc40c823703e084cbae97001b7d17002772d156015187fb3617670bc10086297e108235b974900c4910ec623e6657a8033c1e9bb827a9b38b0051e304680a8c83c5b0baa83e9d8262b3536014145fc6e052b23c8305463fe5d829f9fc43c0aede954a000d25daf0abb78d5804e0b8ac4c05025a94400272ec790883910ee028590788405162bc7e0a922498700dd4c5ca007fb80c9000addbe0207d4017330a368e2df85032d5d8407e80df6020e51962c0cc254afb058ac5554404ca5a80a099c9fdfd01499587d86b388d0cc13558d0dc15b91e0900546120c4814b41994005f4ac760079214740120e8e6e182852b112414b92585a01fa22fbb055e1406e811dc726a80d08a2ed200551e9f214fb0f91c80bccac23c1524e49200940d35120ca46b23c00e1c97504098640a803a1c18615045d56737806f967ec40bf622b30059003f8c0d572345f80ff3b0b8c143123ae40846e7da4092795c09817342c7c009764615608f68c28b155723c51806d15fec008964b8981a4a565b704b74bd140010c538f026725301808eed955005353ee69828da6a06015704a00409f6ae458054b2d8628237b8b02407be184980aac2fcc2014b94e40869d8856084b5ce4ee0031b28c1b045473a62069b9b14743131664c623af171f502a98c6ae01cd41c37003de184ce1888e494d02277d54c019ec0b76c305191ca806e707d4104b9648330216bc00ac5121ab39c19d4949b004f44f6ad05dd3cc7403524931b0026087790039d2e79b86a984725813497799c0956cc0b30be47a4b68087c8366408d99a63c084aef0d5116f6bf8e01e6bfb2dc1424be3a2070b05d1f1be97ce6500a6b22cf4153c5190809b6b802d050b4ce508204b707e406e2479dc146890b6f03d242b7e80c8c923b012286ed44152d1a111054d0d41301f53e51fc2335ac64409422f28a044544f5380f6c8e06081b19f66211e5268d60a57101c801f93df1a031c4b6d520196c6b4002d789e988123256d9012e13c3c40239264960549024258157bd29d410c9d40420400bef3600f4621a002023b64ec0e4a01a5014ecf2e8e03026f55482671f38146dd8bae7201b68638800ec28dcf806a008e9853b112b2c05c02177001187c156028920a3ec2d00196ac1a5c2394b05223d21582a18250401410f52d8096e90df9032e872070231b17704ab00bfed212427a38a0aea89e2382808bd76013684b4500a5c52ced02e98848d02662bf4000689c8dc4033d0ce21045858117028f9e20cc139d4d08c0a288444c047c69641029a1242dc3258d14c80152a3b680068467bf0027237df40a9023ef00a7a18825053b1403a925daed0581141bd0c008d8d701e03137473485a74154c802e085f38064b0d834005b0ddd0024621491c0e65fe19421261b39f018d7a7518043490010248d40eca08c4ae21b04d555e4985873c1904131506bd0097eb7042031e1e1a981ef26bb040698397260a028e03004b25949b81b1a32c44148834a86062074b41043471814058dbd8834053a4309a047f1b01504906227c019143001834d0380381a3e25948028e8ae66801d127e5804bdccdb009e47617f19d272f6480b1c4b7640de17357c054d06dcf03bd7c42a8118c19840333147a4e09da4edcf0bcf79a75829808e16c0806312721a4e468b709cc8de83818a43020811d59f0400a5e2ac2904c157860829782b124148824a2e015aa1b5e04e841cb080e946e3c407cdc05a22a5a1f831052c15620018db59a6011bda001216c05b72c04e2088f901f23c20c014ac209101021204c10314802cf0063c0f9442e71e92ae039705e2400077bf488063b7bba40b4a1d1ba1a4a0e4cb03de77e54828597f484120d1ec4008e6cb0cd01ee5879a0a382129380ec9ef07626cc677200846099c9808147839c1434392c60a262b54003f27585f01ff8afb9005022f2fa064506102017c7b14300fd46a044029e3e17618c605e960c18583258423c1a8dc2c4a1303212fa4e38304e6116e985cabea09c12e4b4c2004da8b74804150ef69807e81ae380ad6122ec15d8f4e130028419b90a00a08ac83089c1872097c5ae0419f31f5bd81b334b9ac0d81fd1e0061cd329a04c35400a84f6c4c5b030d9b317c0836dfcc1025580106028f8151c03440ba0c416fefc01e04276e65c82828af55c07ca28a86051f081950d120d487009f46f3040bd613906081cafa480cf93bc41803e4387902b5a1806c05ca6f33a025f860bb85b4bf60c00ee09edf01616cf29e0c3b69c7e093722fcfc05ecadef207fc066d802f78464200c5c6a0600fe9574c6088ad38980376798b80039aafd04071a3018406cca2ad6047d07b34015342b4bc0b0a1719a011252b8024343cb40854ec096dc1325380f20a1c3c4be018e8c26c0129c2665031c18b05401c9169540cf9386270170bfc66412f5381fa069e0ef2904e9324a781c63d6304092a03bcc17e8e4c4d0411622f002868f41b813890c0b828cec38e508b08a4b80034298d080b00c46841457118f002e683a570073c6534013252f0800384f665703872db8001d7bbb32412b54e0d4163cec5fa09e5121b802612394ac27162c86e08bab6d8304a70f30c00dd39fa5813491b89c09ea51d0c02024fd9780eec425040ccd7855818aac252c044f5d8c282003356c002162f9de15a29f304005584ef1819fa67b9012dd1b298082ad9c53044e1b13f025c0af7b8504984b9a19d21456b030c7c8c084ea4077d00732259c00664fad08005f5d58c060c2bd8440ec1cba8c1499001cc04ff15e3880dbc206d412854b838110d164d704ed2967785a33ea000130d139c203e71188404f71d862810b43a3b804562b95607bcd5d8908c18ae670177b00ac4307da29b809ea0c0f404e62f46f027e0771c033e44795c29e849c6f04d715ac0021324b8fc064a268f20820d606a04db18eb08c1045333c086a102cc3392a172404ec2a81980274533140dede28a020c715826019088e5a01603fe50403a1f94460478fedc204613d90b8268881600302805d4e09a81e97409ca4e793864ba455702990a7e88091ca090b00628928600e20f9d7802ce261c209847e0e7090b89a53822fab15a00f3585bfe029651f610c5f49aed8a73012434064a1b260009d14097012239baa017ebc26c42f390ad2e08d0b702100f96d15c021382ba2473a08812e093c9c80a00f64f597021ba7c7cc00f5e1cbe21610d56104ed1462181b73bf2500a0d0b63807d4d94b704ed09637826911e4ec0a79c2498073a4aedb00708983d063b23d6a4231c9aec4010b0dd4f016f52d8e010343204c048a2294809428bd1c00738962c82660915904c5091e2610590a98004a14a03a0173bf2310078a1987009840657f03f56986980633ef82c0eddc38c8188cbe01300d288a0281f825e9280961755a0250f030bc00e87d7060120c2006c0e7dc913a261c373110c393f31105762dba9c330cb3a2c08f4835a3045e406f2026c8a2310063e1a86009846e453047452862866c0c52d473705c89e09647f444005572f3d846328dc6827f60c23818e6a6877025d4198b85d8b7d204296e088fa29507f0c300758781d02480c075013586587800aaefe4302807ea98023700284800d9f041e15be806f51a5781e3901f9b41020013a1d00c328109d1702b74ed6f018dbc43f8207932e4408ae4c21f03c34c52d8611aed48c10099417a19248f0900c285fc4f05a4bb8108099da24fc005c9ef1a00aa8685105e83582a42dedcd0640612f504e0c525803e825e90b44c0e00175ae084c86e0f036773e5882551a542c09550be18025e58b4713e80f949816fbb26440c40416060704db55a0b0e78280823d1cd66c07ee091ba1472fe53c011d8526000dd23fc58051607abe09723c1040b777185b02620892f82abd5b570236aae6ea09138542480abc2615012403436029566e450007e81eb88635a115f40d552bd36071cd059e00918408b82529d01440a0c77e42023d09c6a04ab2be808620ac11cc019d9bd62169855ed7094b83c6280e93b18480f49a093618ac679e3012d2b79f8d5c3ab6a810381dcca08f88d4ce036e664ea80693a191c0a05ce3da025c167481446558528070983cf00985be454138701d160a313258f064122b20411d507a7609088a40c032a7620881d7090aac1099699b647bccc46c02537ec560459c1a3ec10b56988609585d43e04a63321000fd1bcc781240892f206246eada0460496920dc9906ac870fc3d4463506fa09c034373e00810a9bac60049a0d8fe229f0390513fb5a8b4060426a75c0ac9b8c06096a330670ac578e7f00fd4040282b89e38140752a7a2003e14032000fa266bc40035f1b86188c43a04034571a74000ac1d0203288b90f003babfeac02925ab4d0070baf8702395bdcbc07e6b8947248c1a8b8023a93766c29bdcfba00140fe17801e98040a856abc52100b392c57c055cf4498026b77ec08226a820a40ff96ea4002c5034a502307e8080144bde0000d31bfa000490fb8250a9d770af8205928900031203a30084aa8914031468af3016badf9c40532031ce1870a6891044550e0f82491a104c0e392a4a800ccc4eaf023b3f77c823d99b4e41234d590e02f4fe52100678261c81cf3096600b8082de019122596000db1719c00574101fc128864964080018a4f01fc7b4ad847340838406391ae0021a283b13008a7f0a6800340f1bc0869f7066063ee589c047e3b61502520461280a30f55ca10265432e00448125f023a94758c1280608b4277650a750ca113415048cc070a0307cfbba001b678b1702587b82a824f0cb144124c41a1228c672d3c02c35f929863520027c29d5c1bb00806a4d690c242f4fb016cb9254c10693ca9214a8e31d5
private def patch119 := 0x1d9c12c6602ce8ef1a012cd94c2808221b75405674c600051a48d83016242cace028c42bdf01269ca36808ec45ad00fe5d9cb00b146a098026b98c200262b536a01479879000b0e22964006792b1b82a0a386ec0276730f0176d14d2114b1680f80199c488300cae4a8c60934ef488024199054812ccad5f40cdc4af3e1928c1259040f8329e829689493433e57b34e09320e6f7058e2cc00011dcc81fc0b65f2d8805ded232f05415701780790c4f782de63b0260866e5633054150aa0840cce02e80ae5d6dfa05eb0866f056741a8e026728a96811e8ddde60562ceb4404567ea1c807406cf78096a284c80b2242c780ba080f0f817216be9806862d4fa02de99bb00908665ba824e38363022c645c721515259a00a8296a69084527dec015792497a052b2d42d05163cb188188c4486c11518bd0809b445eab15571a0f106c68983601089dc4101055102ae03fc84c7702c90000280ef430ed81128ff6f30b5f89ed60036af1e2c1325344ca078f1203f0d8c1ba2080f445c98015fcc4828026735483141c4938486273d2580162c1d1460a6cac45c04267a2df85834019f809522e4780a82a24af0d8b06601854019beac06ad4b73007231254b095f9a034828a15f9100e8a298ca16631fc8a1156637b8005e8b5f5005746c79e19e453e7604647a810028d86292015691195809cc7aa62043a369870264b395aca089e2e2a2ab25e18400b18c1340662b6711425b6294e20b0423c5505761aa88802119ff1414ec234002b022982f02025cdb8803c855f445289534b805ef228710bb787665822485ac50083a0e5383317279b304dc67c298151c588100b524908a0a0a9f5c1042d6633982418ccb98157cea96e1aea434b0017b7eb6b82bc8212f04225736fe42650ea8d05760da6e85b4c5e120124dca806006c8e7ab0ce36562f81a78eedf0064887f8207930c02003ee3939505ed38a9883480ffb9e448b1363a01f0914e281394a02d010cdec25203cd245ab042d66b32861db9078406195ef021a88455bb00f1952c382aa8c16300efa1885413172d4f8055f36a3d82a80d86500d9a18b3e028ab8b7604bd6b00585f5b9b8c802360d56208d4ad27e03977ab1786b981b1dc07311ef3008ec792c2025294052820aafea700b50e3f080a8c52992099b96669822fbba06c159c751da0a6e94c80036186cc00246b754941508f62540a6c1e9d9012762baf826028788010d01761e1336e4f1302b2906788274a4f7e006c9f958207e667f2004ce63a8581824730500be92deb648b40b6f303328a49e86a0a1c1c00f9db6cb805872100d151b083070153c823f80e4e1d096028051bb7055c2e4478257a5493c156812a7009c8bf4d003956e94881f740520806fe5606c04d325039056712a26001f4976800aca0dc82098aaf1d6046a74220028320875014d03e38610e72c0fa02ce8f8160264878a0c072496f5a134694f8c052c4964e021d244b1808ad25f000876da9ed056020c018a1b3c928453298f19405c4daee50bae84a270258b086441451469402738d7e960135934b4823b198af02419dd5e8085aef529053543c4606ac0f93600acc5af1e059cfa272022e89b05810681fea031a592bec3a906c49505381b4ca8092c9e4f804a553ef00872ef4b50b64311a9826aae14fc12999da100760f65d601299562c0099c915e414dcb7ac00ab81301202e88c8738016a20e6000543e76c02ff290310138928ac81503baab007090b7180a7803979002565da2002f4ab09805757aeaa002aceb3d00e59502c86628d39b40cf608b96064296b3d015e155d6819220cd340cdd5f6280a1e949100d5416c2502aa86712054f8da8721335264cf013f9425080c3c9543c0e944567e15bf1019b04e95747886900c76fc0d6ddac9e0950c7d280c567187c029b907580078a45a282a3e0d1c504bd211368241977a8011a53c4d6155a62f7a0d28342ac029601b670072a481e80026dd71708470b1d80157b3abfc1448ae38409fe02a0a02a28aeba01ccc1a0740df6052d801d32880002a45859b809aabdd90203e2dc160a8e4c45900db94232027696583412b891cec025d268d302fb89099813a41f89004da4e874082af08c6052a3e61e022629e9ac06d64521809b49fd8b09445eba6001d4a00080bb816ee60a841ecf40c8b63eb602612c35b430315ed2204b0f8a80052f26a9d817f22bd1804a23bb3406cb090d304ae0a73b00eeb38c70325553bea06a2dea8102007b94c052bc780800d315260c089ae300e02868dc2081533d89ac2abd89e0e155ef6e6304467028601bebf4624038a23c3402c123cc004f1288f9829c14c1f8043e4a8be02770fe20030489204062b236a0c0560a373208f6be5bd047c69c50829f8c4054142521060045cde6e109568a2f7098fa1bce0148cda99e08e25be98047d6944b827ca652a40291ffd0c076a623150d2c2228d824fa188c4525826d06097cb9ca002c042da881ef3d9254123ce0cc80a7828c5e01bd90a0680f148106011a9a91e60970b3138053523c0600f804fe40111590bb60944c1cda03d67b63f00b2c3f8203255483d60766b52af053516c5805f7242b2005ae440d826c625341030f3d7a00280a391b02c361a1c8076a786ff00b391452029008853007bc3af180950b295f04632eb4b813c45f2a804e24216e09d27a99303f556944829194836c28d43870419da4a1d609e98e660803048a1101454c521807eeed4bb10257bb4e0147bc19c412b87c494598eae09a04ae550b901c0b05a902c36198740940b7138043270648823c2c076029ca2e8560a3263cb800bc8fc7b8239b3238006d232aa00a405c00801c489ed304a99fbddc0395dad7a19f48a46b0294399ac827115375014a06f07c12c71d0fc04096330b820038758005c20b46a2a2e568dd00e77576001deae3a2012a9103d62792bd273089f8d6ad80054810983398ffab40826e580a0cf908ed505ffac099c13bd1d07e00b511ddb02187df2500d3c24828138d16a3800871e8d2032082c84809640295010b5b89c608f6ae5bd04ee45a46009b0d5e281368bfb86069c50b2e0b852098e027b1fe32c2b4d49e260718b3aad004f870fa81d33dc1d011692e4701a2033122026784ad6019b3f857c2fada33de09d68b84e08cc8a8cd0148b2ab6c0a6203bb0018efd6630c7827f3481063ee9040e81b8410078ae915f04da4a05881f03b006812490bc0204b6f62440aaf85699828a1220dc31cd5139a09c4870f205093082f8165bb98f413094780a09bc7f13c0c875f8040147bc890c136d241060828cf1ab04c65023900d7a1ad7024222eaa000e70e5dd00255db9480a498edd832e057424146f14c0f00de80b1f8a5e27e3e412cd30ac8029f198e2011b76b4f826e23f178737506232155b0e00e04f909ab681dbb1593013e42cad62628fb59102d638d9c024901392402be1abb61a20408050ce928ebc8522c4c1e80639ffc6010930bdea00618dc3a00d9371b2006fdebcc00528333590b038168b8261a760a00b761287a0a1a40028041b43140850101adc00c2096e6c023417f7f04941df1b068115c1ec079e0cbba01971a83403c475e5a046dae3c8c2362339480393121410d082360e821a3443e0339c36b1c04acefa5304db430508665105734119554b780718c3a6502836236c81ce9d1b8c71195e3be09b288800105983aff02761ac37c11898795a19f628d1b01f3731488141c351dc32ed3907602aeb671d00c82a9ba0197bc46d4245db9d8e03c1051d702da7ecc28619a558f813fc908c2129a2cf7504745dc490201b7503c04cdfc45a18e8bc058036f7aa66068187222c3394e58e8080c7f68a02cb82c6c0560c1f0c4011163e4c09dc594dc097a89c7c81748a5ce423cdfdc4e00f717c2003867728e04d74345bc12f8643981339124f3007c54398021d19f9b007d2229040415049b210357ab2f027d0672b0037e2427e1954071f4028a824a386798633c804e5fac4200f60e7740c9c46abc80d044c2002459985ce15c101ccb0b6d06b83027d0300500a2a12850076ce68dd1a533b99d0274973060054a2619407f2bb5f40106391ad02293052400d3de0aa2086aca47c095371d4c027780139000f62a80a00c30e1730bbe34960818d3c266401e5e44c219b06fc2104b2264dc81ad39f66c2deddd97e24d07bb2e03c45013a020a918a4c067df4c2a04510c868013a78b2c024f9b56cc0309f0c7021230b58c0117531920159a15c4c0a320624408ba7c60f00018926f825597569c01b522e7a03c90a528035246d678520a1dc98054803ec8084cc452700ae81aed85333d07cc139886822196e4dd9201e38666002738213040dddbf34c29bc5683a021b85c270e500f175c123d1bac0072ce945104da2e02a807d3c1958085a0aab200306d3550ab928f95027190a0c409161200609d00605e033b7a833862aabc50810cd8a80606ece4d5e042b5a4c8024924b46433882515407b6da86d026b4eb7f849c43f21032e4d1a6209a05dca204dc0b8720150b29a4c1138bec6409c41c83512101cda4813fb599d00c51b6c2403090dc7404bc3b83c8d98bcf25006a61a05a16f8b7655043b5f827026b11a1540a00d0e4818beb00670c784fe748649a482f811943d44a096e585410be76a623816b076c801324bc0e61762c5de1044e552a5064122558c0cd9ccb1e00c8a47180ac6321898998203b68233e1d85608c67a9da04a6276c4024c2342940a015d5a6173e502c302f574ada8229aca0640895c549e04b8fc963024a4ed7c821415495013188c1e40864bdc6909be7b6f7815f898c842e51c513427f8c9cf608b3826c6013b3d26b812492185204b2fe1431009854920136117cb81068abcbe194e3cd8700d7189aa85893be4a40a39b44961800a8de700f46915801d7b7516c021de545201870ad00006f77b1e00b7b9597c0f19a0a9605c4f412708878606282460dc71408a9b8cc00518f954804961e8d401953c20e8130c649ea17e618e8b00807811905b929e9b4107c124c209943081d04784d4158582bbf4500419f73a20396fbda009771c7a3821d2556e00605645d20728dc8f1042d5b07580f340251810698008e07608028201b35eb66065f1032ec01a528e380894ad86409217e8da099889bbc08e383bd8a03589071203ea660248415b31ad80be909dae00630a48f048643a6881a7b596f402b828e9a13bd011250496290b500fcc0836402493162628340a65801d268d4480de40e3a80fad38c12096a5181a036672215825b13910c260d65dbe0568f451a04774746780f936f96402560d20804acfe41200608480c8a5093449c08594f5b806964ead30c674c4428159a81b04326cb9a26041e952f701f080e48060119791806f2070d408ea519a8038262ce78000044d1428d5fc81c13de54f270af77667b824d8d851012707926e0584f445e049a2109c0a578a631472d00510803cd0144d01d13af8c00edbe95942685bbca223f0d92540ca114092865a02d09c029207226048e77b0400cd2b19b82071dd85c10e4ccbe608fa5d16a02201b19202338e27200dd9a82ac037aff4f9031a6d8d1017c39f4e00af008608093852ccc10da778ff80c7c0a0043200f90f60470bf69413386d4bb00bf2dbb18067a0293609185991e046048262010b9c8c2c2535e838e02b25ab2b01114018c012197cc380ba5dc836016467f2a0b0062318064f94600c4dd97c3d208c68c4c90b9c660a0024087d5f406fa00040009efe9520bf45f218802da26c400469e7b8e004c3833802516b51a023f9d42cc0469bfc8e0300f51a300e45197681c4b5a0500e05aa1d402a30201104544b0240a3e0496040311e9382104f02cbb03160cf6f0227a62020267e00024008c7d3181415297100135935c1c08bca0e22193634cc301297e89d01311abbe8007944dda03d095ae7047a096bd84b5318a5c0a6937d6e0230f51aa02914036e017730d8bc1148e92ea02cd0006e038e5fcd481c2b1861c1218ca8da09026a48b03666ca4e823b1df0e00019eab5a0640a366e010580a2a003ac043089038ee3e406dad74b902547aa61018b854b5c102d6384011da39f2d
private def patch123 := 0x1ef4500f410da0b1760a66b68f80b2792c700457cde49c16706312a089d0181f052c5ea3202c59ac0c850d1ebba205ab2b0cd00b79c86306c31cc044204674078052d211ee04552659202480b9c000ac872f760a7e10a34059c02a23023484bc740ec6123bc1412a779c11f9693b006c89610442c624d88002dc8afbf0d2c4f6d892b7a2b148015505f9211af38c0803a38a0aa80424e405400de701ae08f6e41cd080c9c45185e818dd740fe9d74a2291af109603f776128804c848f800b8054f600a4abc83903bd85ad000e84d30782e56252fa17211a81b0044737a1051eca16b40df82570c08170a05808f298ebb829d2b134c03b5fcdf00a5aab145128d96a3d021dac2b341600cd9381aa48e146057d3742b01b74732300a311d7320aee778000b018a9000024a00f140e8e29224113737404045a7d61706ba090604237e5ab74094ee842003626b5798185404a0014e0a142625a300a9904996aeea8054b9ece023e66c0a209c8cd1320019677b681bcc6b03401f9e862a1ab2401c60205986548268b4453825d240458051c6bba814eb6800301a2257d8811686c62404ed2c83a010098e9e02c095209015a42d3200af05d4d2010a9a62c04d7cca10c0f6a1b8901216dc74b03756118801aac6e380632815faa05ef2484f0406121a100db3efb9436142695e242b112700996944de01271bbeb000c60bd9a0a8e9390805802500c02a924819c1339af89e09bad14b004a272a2108fc14fef84d523881c00c3340b301ac117e501e70b5d6032c9c005e01593441c038e0dfb902532f2884133da91a40a8248de5033c7356202bd14e0940d72329cc04fab8f6114d659cf5022f085c202471fd5c007403236802fa38dc4001f062f4404f2641683147006dc04562578281f3a34c7832b59eb4608ba16b06010f8c12d84d34c20b80fa1edbc808fa722d0006473595866c878a502b4a29bde097413ab50d662ba8d8628bd51c82a48ea72e014b249ed05742700a026732f4dc01de414280a9a7bd29087c98e528a50382278155cfe1020adc1951e01210c1e481a246b1080f79d546c03ff2c0d10023479d4829da1057404b5b86761918c121e0cfe5bc8b81fb3539f40fd1f03600988d0d02036275748000345798408e0217662820ff49303c48545880cbaace0c3165e28ae036d19e250555130c402a49f047015c41b99a01193100c033910bc001fc3c07980ef53e6240ae81902a151a51097829889d7c00e44286c6074b0c10c09548af27829ea323a40d8e2b8f8067ac8f01017081d5882792e14a46bea3d8882846fb0310d6a26c058142c952c0087dc960e081c6bf1304f35e06c867da2d7c44df5af57609f630a4d04906f676029c2432d027b656824162afe2510b657952e80b74b336c1181a140a1471205990c4976a960a1534e8f030b14058804ad15a0305384803a0435cb92f0302c88e3e03bb2890f0d015906582ae15b3200e19f93f2010a003c104266552f02932760cc077a5319e05e31ad1408d395c908203bf60d812b5ac87011e32e03a02919048d8179922e105199a93a40583135d001e38453c829725317c6fcde237e09e619a4c02ba8b4d486839258742c72173a0082c3cb1503a58560200e8a75e000a1a458d41abc0b4ea04374596781a9c2c62c14a92a80809fe43a28016c95a3a0606120c5406306276641c523da5044127b780036cb31c4001a5818e11992c84103ab79efe0979079e0c4dee191e80a887684f0bf37baac823938e03c1411570bc099a832310cc95dab100e448c5a406f9ce5f402dd24d6b03cd79ee480cba1ee480d9969e0219f4afc5d0d5b12a4a8249b6029c347916a520882a4e9403ae097a181584782803570178ba397ec78ce004c84941017e45c4000521bce3003e92155e02a16a17f8043407a900fb17b53e07548631c040f7ac6a045a8aced0486a489220a3c109d5043a5b933019b3e789425f9566d60574f667c03208a053041fca81c42bde2c1e609d89a98c0cd71e527026513b9600f8554d9006b5029b202ac8291484a84518700b3a0345e1a9c454210111109d706a80192dc03101bf60022d0c25c018d00fd480934a21c854ccf384c03dceeecc052438aa70252ae26c84cba11b320a5c6ed13041a66d180287a3c464350cb8846070a08f490297045c4826d28d62403aa4e9ba09cc62e110510054f00a79a30670089631346000d2690609c66e582027e2910b01389552420641039d5030e8a03202a48af2500a662632a0576b8b2104f24caa782a28fc24c00ee3b36c018aa8b6c04fa1f2fe062207bb703451191640826bba6a05451d42c057cc1f700005a46290008a8ef84014f1f9d0825a30f1802812094a6132c7338d01f29102b824a32f3c80f35a04c203712381702668ea280688a312a802524a1e408080af02006f35bcc00c447e544084627b9a0984bc48d15233de1a0a502917c414e09c99009702b66204945e6c9025c28e6fc0e51f9ac0174af35b702af89aac029917e2941504700320a04910f80541140408a6e2be0001464ce2a406dc88b1d032e86c628e9f0c926c2cf61a04003eb1d53001bf8690f015446116811c5ac95009446ae5602de8a41f81f53cd3940a24d9eda064e3375800ee8c8e201af3d57b80ba54be4a2a62528b00cc92c315167f1eb5c014a4cf80a04911794d04f84cc0b00f64546c41384b5bea0a0a7016905301587e023bb4b070099e319b80a623c0bc04896603e01aa9b7cc407963e06e0a0c355b0012663f948090c7f47410c5c1218121920cf9088e8b8e4862a8d1ad014190a960090ccc01b04a721b2c057fc3d0104a8042ee405f88a33600b66f77a02988e11600fa03ee00091e40a7501fe8e06c8212afc88c006a450ae00da58f9109266f976023890da40340c3a35416604d7440b8b5ab5d00d99b7df0070a3c0a206d09baf703208525101c43fb21030b176c4001e220f95052c1800c024b30c0201430afa9409fe5c17908ea8d6b505930d9d241290734a408a698a51039d7de1c866ba8a2482aae2516608dc7ea5e0bf33fb64822636607424986a72000d229f94114e7e13985834283c8b2cd5a24600751799f05291162e85df092c30236db6de21982ad40c12ad8846e821b1b0a882c960f14a09b05cdd404411d15800eb46c2282605fc4b42972af06500c66e57504fd0d7df43418d41de2a1a6b02700348ceb006089e1ac400e1e1d4c13f317901014d8e46880503ff9701398f82a603511bc4404f3260c881ad4050143458a70de07e8682d00cd525cef8254ace2480bb8d5e7e0740f6cbc052010426827e1d03800fcdc9256162adb67705012a4a081cea96af0342026aae066c6ff2503d23d36a842b45566c0b54b16980a20530c304b32470e020b369520001a0fc4208b4badae04925e4030232b30030140863aac0471144d801be1bfbe011d45131c0afe0534c35a41b3530b5b7a8c400573d3a1c6ffc225ae11051b8de02a68667885b81f2bf802f63904204848374c1a30367ae817141d43c10d9ae1000284c1f1604e51f8d188283b8a84881e0b3d4095aa88e300de84105828a82c1f4003a33a1800391c40c040330d5e011d2a8c84019a27320052abdaec0084309bc865a0fb82c2c0dd8c360a0214538050c06c738190b48a000b15d847e072ef48920899870e690fbc3364810846856618d0c607412e7157a300fa98fd901145603aa1524f8a0804b55185480aca88d0011d1830a409da77c8903a94476681adab0b04126d54a200486caedc0b7e7bc2f818a4063cc033e0146a070836b0c050a1505681d63806e007aa11b7c239829b7205022923501f6393128104478d70021cf5e6b01ca88aa201d6a6cab40de5ddada19f003d400012882d08e12b5b24810f161bd0079ee88b91cb0250fb0000c661100e206960a040830b6814af11b0101263ca8f02e7133d68081adb08d096b2fbb482143511e804e22e13e09c84695f02e382c3a06810c42240296310a60164b132819cd7a92609bfae0a1049c0d068c00aa55f710beb27161067818a1081374f7808017f1787202c57ded081babd225402b007ef00694fa80b04b44ca560007b12c0c2141b559809ce628e603e9694cc0e4b2814d40aea00ad81630c429801248a87101ff067af00d71e99f425defc95500ca6c1670d738f4cd00061a65ba024cc8ef104ee1c686025d1486e8254a2991e19b2754ac04811371a8d28945d383079793781444f5e2204fc046140529c1c55006d22588003870f9100ae360f5700a5af6c1010a5523fc0656fc039041568e78867c0c5130115d7920415a8a02f302a382487812542e33406d9bbd4a024e9833b02f54f774810c93fd5000546aee00051089c70a5c36f9e8c76c541cc05ea268a212130c58a0c0961cd581b6bbb48422422a8c8099281c6503be26d688489c4a3cc51541c4c40632bce9d0261709370634ac844867f21e07e0722cce15045b534cc019233498c0d39eb86e08c88f5de099a75537025094176011e52e32629d84006204b91e4d6801fc5110013b85111a19a820961022841998864e8a77c03304f79c008b8b90b32c172354601b737274c2ea5664a8235508d70040666c9582679704640791ba524191e6a1d1015937ba8026599f3f00f5197b6423111043f047e496c100e6c1265062680f6d007fe4b698048b2f8f085dfb8428806a95ae12114b12429136b776430568a0bc18070a0733814f20173f01d53e79c825f85562009b48867806a0e956a04a64645c81c8ad3954089a1385419903bd5000187b51804bac373580ac87165c120ac36e704894be8a017abab72407760631409b05301a04525928a026f0fb18822b5c551a04945773a0bad50138125a84f66813884786011cb0c13e04894aa9001842e7a58114571084099847d1802f26a32501813558f00966002aa11611081003877442c81acadc9bc008dd64ce189eac1500bc14474301163ea6ec29d1f9ad6097e3cd5c02427351f8574b9b79813784a03805a6e5dfc032e726d9002942d50811855f0f402470ec5c02fd7c2540428294c6410c942b8e099c51c87000284ea8011041d1602722150b20818ca85701c9107a6808ac371c408793161211450c10a0188221a7062d0248bc29f972d7a06c8d71ce00df1c1ab802d2c1c0c105d6ab10181ebed4e0cb92f282817ba75b2002a5d9c9a08d899d3809d3147a4054c3e94d412dc552ac11e4e7e5f04c92065681d1a709a40d3923d5e09544f55d02547acd8807b33fad433246f182030291f1d02618101001ed841a80081de13fa06c028ae404b632e5288923e27c00edd9035808989d576042d5e027803043217000a9f43da096e580e30b4f74a6d02519dc2f4113d4e22a094a78c69129d758e9820831110811455598a055ce91d6011a824af0a6581c12c43da121ec25d4ed96a01da8304581a1960b7c08e9cec32091e808f5023d6d32c00fd1ecc780b19f091012d25f33c0243725118518bf152409b5f02a8079a9fe29036e4454e824396064c05821011801dc76f3212531f194060d29569827620a846060cbca6a0cc208243061e2c7054104040cc4054c7c2f704091753305d0b6a1740325e142e097c3604001ce81e5f81223ff0c02ac869e2417c28c639102a8348788c9c1335005c9d046c06d8e10d309fa3c18c825d0de0ec1238d226c0512ecdad046b4ba3c065a0403ac6b31844d607feb9d3c044e4da97046d29ebe00e815ec300660af26d0aa21a5890098c1c16c0b89dea06085a1ea3603886e41488fd4022e0000dee3b407cac68c6046e316cf823da0e3a01264db0f807e452e600440498be063c92b6802d3dc1a1c07dabed24015882a3905c5088ad823fe0a98a1504dfe0200f752d7a0c70944ce40c15664e21120fe9790ada78460094ab3c9280f659386a024904cb008ce8321b8190af5900033a0c80019583e8300bf33a31b8a1fa8b35012a07914202e0ffd1e02317de5a018039c4d41194d231c1486523150bbf66e34061585f8a002f5e6bc011cc6772b0a362118d862c25234003b20989418d86897204a61e44081ccb493a0027da151a08d65a59000465cf65021683b8840d480c59413a8fc51000d8784f602261e5658071df12c802a8fe92b146a4484a8a3e13759c1024b1c5a252c81ade087981c3f819eb23784244d15e10090c0c15b0c942985181bb3166bc2035f72de15a871ed713c55f8a201a2b6252c05adfd9b809205887d045d45e3c81443cc2440ab5a7c120452d9e2500ae6a737808f4003080ba17649a372a8b250012e7e09a024696019400c597d1a00d2e7e14032671058054fa4aafc11749fb321758c80fd
private def patch127 := 0xaba4d1c9829dad52c415fccd27a0b1246145059506a898042a89ed43379bb024091a92aca019e9ba4e8043ce81502d764382e0966e650c11f8972c701fec381f40f122c0200a3a2166b02f7459c704b4cdf10814415939000ed2b9f304e46ce1602a81e96f005c64dc20025021bdf02f893e6802c588d4d0085e5cad60b3032815053b53c9e08644de3a0226e7201c08acfa12713e68649c00d646d9880de4dc6f2021726e1803af5f187829293a92c2c96462001a5451a4000b39c41002c19b60802b35d3df62b1061851004b911220a1bbe661c12c1594d0122906ad9044d7f4338630bdb4700cce4593008c8b62a20bad8a288000dc908c00b261a4c600b69a3b504ca14162020c413440232dd167602a7368450567310c2007fcd8370052105f800ac484516042870d2381773d1b1c27f0a6f8e32f89ffa7050e1673702bf1a81d0143851cdc0ab28b51f04697bc1a02c885a12c029cf778c0176ce76f010f9b2078087a78eac20de69a1403cf2e94a00b19b42781edaacc380e61ffc44191eeacf1055c4447d848fca279c16247690606011c99804ea3593c01ef346ae00a22214b010de96fb123df870180261b7813c20024ac2002712d19f0a259766f85032bbe1c20cd3ff52030cccb660298143da0a82b130e015bc9b2a400c135862048375887028caea084119dea0620b0c21ca600f25cbc400ef3e0bb809e862f6c27c50bca90d5048e62863d2dd9c80f6e1a0b405e3240a805742b08002bb0395040c39a2e2801b92dd8404477d405819bc556840e7620a7208e2636ec04271f59505da2cac2c0fbd7a5aa06550ba1004f63b32505f3be77640022661c019aed00f100cf9985f061aaf3a7c2234b7790285efd0ab027594c610e781e293015fc3193000e11fe280d414a07d05643b3b5c3079ea3320ad03a955034e3bdb6028ba7864c15b4d0808085475b0b055f144c302180ecc7809ea333ea014d32c26051a58e45024fa0da742b022342c1a7a8bd3f057409e7e00bd363d04296ddb5d80aee3947915045dc458159c960c033a0e54a00a58501f40d55266bb811dca82b45129a5c5828d2d75e400ea84d52090ec3a9840ebe1c8c607490f8770553272bb829128f3dc115de406203f32a1130a2e029da01b3c3960c55009e3700aac7b84702761add4015a4901983075f798e0aa67e01b09fa17bdb80034b947412e4e4d080938a8a4b0d2750e4202a99e612001fa5ca061562b275002c5023cc829117f79c0f4dfcb0e064f1a87f13705a98782491e0a8c139d8683a046f28c18082d97e098052cba33c138d880e00204c2f63034072955020e39e7742e8a1a89400fcfe6cb03a421da88ab605904c432e0c54c066d18455047a71e6c8014c628e029ee194720a0a4d6270d5a30c48008d9d9eac15110391804532843503a985a49829402e7b815942a99614570826d04c2387358285aa63a00b841271a07a6a56f104ec598a2858bc682001009f5a160a429d0a70ccb6561080c5303d6810cddf25800ed2dc56051e1bafa0450ca35701461468bc0aa211151055e1e45f00a54af2940080ba76802df1e1e30995926bb81b6c4507c0158cff600a8e754a10add80d238178b1bc40289e084f80521125ee03bb8326182a41d30c84d1a22a420ac41d85500669528e86b104e1282fac57e5413fd0c2520c9c3fb3d824e94ea780536549680abc2785c01aa0a1d780214b019435781306a08180d3160d3740e2c826eadd4702a8e0b47801ab152320886777778620bb034431d58cbcc09cab9039018793a7a82a715c21811b0345a0194c3da940d5719a3000b4094ebc14393a1b01666f0a620c43724aa869620836c47f42a7480ab00d84a083c926b806a79371642e48cee7204b6d1312090394e150293204420344886bc229a210a6004ed58a47821f34d7b40fcdf50be02311b1e6102b914c682621d78f8446e4ba600882eb046043072eb400a2ca20b806ba32bb4189ae0157095a42dc700d8bbdb4c0301426f60a784e12a0d114c64101a1c421d814e4d21aa03b72545104636fa7a829d17b4041120b4da8196000a8305442e61600db1f1e3409ae3e92a0a865d03a02821b7c58985337b8c15049c1e21a8e5046e09239402e82a7050280041e4132028a2e509a03583b59f828116078833297c8ea19f0a30e203bb44583068ea2b24809d1266c4111ec734208278a50d007cc993902b2a28a94034b2543309328313900d547f574313517d3614883e78f04fa0e9030021c8d5340e2e0c8e602ac5879d0cbe1e12f862a38139c014a4aa1c1884c321b01d9869138069c7967c08394aeb40a567680509de9144e060aad89d808955ae980a587402c1899135d400adb6ac3007da3ea2405eb1053104ff4729982a206b1b0344cb132419c4ad421053502a9781fe81ec101191b88440a1c7555a050c350c100a949215c0c99fabd8281ab866e02c18b45381e8b4494412b16f2c202bd24050003163b9b865eaf407009ea2432c213d08a58053b2102c84b71a9e3814d882194042317587024a8c0a5029d0f70a414f0570860a7a1101a0cc51272181b4c1a1ac11384f5860970bc4260505470428a9d00c20810b4e157c00ab165dd053519055825b2ed24c13884fc181930c48e3052611c9d820b1aab44149cb913001fb224ad053501242816f9ead2c2771ab5f4066e4234903fd66310803e4892e02ce6101d6091655271015787305809148238411719e2ae08c0d74340c3e5132f027e0ec6e8045e3f9f0171cf518d0cce51297065f89f8e4314021d6807ecee40105171f2a181e03847ac14702127814ca3477602bf2f3ad810445d4f006e22b31a0810d49d00c9a5cc900568a4ccc014388f2960509138e103fd0c374826729a1a80f71baba0034ace305092c8f06a0051c783fc114802d5010ccaf34808e98a8d700e7298d0c06ce1d3a203da3177f046a66a40027207275c53fcf78e021b00e38e021782b008066c6556c11c5950a211571c11304466b82f01a28d9cd0146c3718c05dd0a0d1007f8f23180701d5dd834783f88207c2ea4e404c04b0ae02649be71033e44c30c0a26204fc0d082bc7800854731d033bc73b32082a522bf022b5d58780f84610b00fed2f51c09b679569036e77ed4026701d7c409017a60a0962745e5045d48b19815da71c700a28a96b2069efe0ef025989a31806f049e1c32a08fc461690f3dac1235055b7822c15d9f813691f17008dc9c5fb04356b06208b043473c040e06c5a08e4a0de204f5250ae00e843c6400f196acde08d23b67304e40ced60087c5d4d41019b825c0a1c4400600968baa1827610c5f40aca1908406a0c0e9a050e05c5c827d9872e012b5528180202fd24b036d7d21684a2250d4012d9468ce0968a481f015f29bba028286e3f004023402801db15d4001e37eb1200fb313bd80ebdbc3860a1a2542c02eb8344e828680b0800128796fa13cf14c8a00c7890c0827983d554014a0ac1c01b5188bf0cbf39ecc80de1ded680e7c8bdf0086ac7d6005020a075002e3bca300ec0dfdb416510006b0c2c1875002681965fc09b044eb41306c2f010c7e5a87881d130095c10e5a082a05da4533708cb864dc8c03c63050011df748c03271585004fe1b25781a0140c6013b4d287624326935304845649380263e39500e11115a81990870ea12787412c8a6d9ec19814040685849ee0b8f90b6e3af768195ae5aa41350f619607fcb9604045d30b25809ab3fb800ea506d7e0930639ee00ba836f0826022c3380f29cc07c10ae70f6104f91b02e80e74480b408ddbcd18007b16445021c87811843a2c2c80021a1d2f600e888f4e11c98807401fab6638813b45c1fa049f0c45c04ef2464c0039330ba40e89d399e032111cc804e72f02188f130aba011989ec84003ef664f0cc727ec2025711b7380ab4f2e4608b097de2004385ace86489787c00721d24e207d22eabc043f46d1004b644537c13741529a09382b1fa09777e10981ea9caaa410487b532069ca62b304725a02d026c9b402c2a6ce3e5407448c2ad027f7dada0557beb64426721ca32079c5a6bc004a8849580c33f281812852d1ae0978848b40462420fc85899abc28066a2188803c708d5824b64484f04d1c3d300016e1d29408dc775f913a473c2a04dec3b2480bb014e502718baa52044814f30049bb97a1010a062cfc09a0331480c495de6e05cbae89182ff0e54fa09548dc1d040d4891e8460c442906062142f401b90ad64089e4e59505c63a41c424321aa46084e22279001b88a4200b2280c7807da1706e0326de68f0bff6806886710a80b41334ca0c603b50c05f115e824d0041401fd8c0f35843be097e11d780cd91b268005a3ca90000721f9880230e7e7001d884a7e0d2cbb783013548a95e091492d1a0c7753628826f0501d8069ce667c076ed0d9803bc6a0b7064aa531fc0e95c600c09328353304d02286a02272db1b806d976dc60604f8410115d037ac05f534e1cc088e0e88a08daa884801f884812822c2b43b00ce0935ee299c36ce000af073ad804993dd5001161d80003b503d5104102933700a3c30280318158016099c214d5048c30cd3016a38d7e02d8d6b4b8285ebd09b04ca0307c0148b1ba40079079686094081c8a0c3e5be150194bb445c0b48c960e16748f2bb0ccb01e64803723fca030bd7800615d6f6c8100737b3058a618f5370133c02812151a1372814814b624005142741c11e1142981572ed9a903d91954d0cd4bee6d40ab1ee266098e118ca24c30447886629031cc057564dda04f04cf220460474bc84c785ed200301fa38a0012ea24c04be010820054c2d16c10982ccaa0810b517f0ca638e4d80e2b19ad00d913950e248701862048149230852d900ca405bd87588080c4fa6509b472325824f1ed154321033390039f0641704664f25d065a0584ac12b4b89c8041f03836038a6fe3a825b1611d40f6526c762654edc2c080b7a304026006a30c11295989a26fedf0de094d601658661868118100c3ccde1020f1e1503817023a042042722432accc87c489e94d6e03b16b451805bc095b00b69e799401daeee2008cf6f73880be41b1d81244fa15e1910830c3038b6f007842ea97bfc06020d0680546ba294013a01fa2065e8210d80a056256218a2a349e026a7c68a82432110e405899bd3606bce38110255395848e340de75c12b04a2001818bd45b08bf7710c0139182c3402b60d1780950520ac003661b5f85f52f35180f6544bf208dc8a0f102104e57408c531fa8c0d789f58609221117100261afa00039c084e41189002b608c479d73026a740e881e7b2d0d003fd0e62c17706aa7601107570d009c344a2425c5f33181712c21c8018827b97023125208823ca0a81a09206f01603e73792301a2aa89700ba927d68086aa8c8000ca8282a00c1c082102f85890e401982fb3a049c0d28c093db95738127014a3016340eae200e57aae180fc134c7c327c9b8d40756ce8d10a157e43580f5126c84514cb737c091c624bc29a0733098476be26680e88b7d0e08f47c06b03814513604e6bec488122c0229e086814e0e0c531c0ea81a831d75831ac9fb12141afbc3b09d32a18e0141b1a9680760a463801410303e04a012e4501c8b394640221dd3de06ccc95a701ba7ec5b806740a0cc04b6028ee040ec7e780434392e105343d719c2b91d708c06bcdb83d01f07de1400e905fc8804114ddbc08ea1c5790c5b230d40080225c102ca1c394608a26f57b

private def residues : List ℕ := [3, 7, 11, 15, 19, 23, 27, 31, 35, 39, 43, 47, 51, 55, 59, 63, 67, 71, 75, 79, 83, 87, 91, 95, 99, 103, 107, 111, 115, 119, 123, 127]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem complete : ∀ r ∈ residues, goal r := by
  simp only [residues, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨of_checked rows3 patch3 (by unfold checked; decide +kernel),
    of_checked rows7 patch7 (by unfold checked; decide +kernel),
    of_checked rows11 patch11 (by unfold checked; decide +kernel),
    of_checked rows15 patch15 (by unfold checked; decide +kernel),
    of_checked rows19 patch19 (by unfold checked; decide +kernel),
    of_checked rows23 patch23 (by unfold checked; decide +kernel),
    of_checked rows27 patch27 (by unfold checked; decide +kernel),
    of_checked rows31 patch31 (by unfold checked; decide +kernel),
    of_checked rows35 patch35 (by unfold checked; decide +kernel),
    of_checked rows39 patch39 (by unfold checked; decide +kernel),
    of_checked rows43 patch43 (by unfold checked; decide +kernel),
    of_checked rows47 patch47 (by unfold checked; decide +kernel),
    of_checked rows51 patch51 (by unfold checked; decide +kernel),
    of_checked rows55 patch55 (by unfold checked; decide +kernel),
    of_checked rows59 patch59 (by unfold checked; decide +kernel),
    of_checked rows63 patch63 (by unfold checked; decide +kernel),
    of_checked rows67 patch67 (by unfold checked; decide +kernel),
    of_checked rows71 patch71 (by unfold checked; decide +kernel),
    of_checked rows75 patch75 (by unfold checked; decide +kernel),
    of_checked rows79 patch79 (by unfold checked; decide +kernel),
    of_checked rows83 patch83 (by unfold checked; decide +kernel),
    of_checked rows87 patch87 (by unfold checked; decide +kernel),
    of_checked rows91 patch91 (by unfold checked; decide +kernel),
    of_checked rows95 patch95 (by unfold checked; decide +kernel),
    of_checked rows99 patch99 (by unfold checked; decide +kernel),
    of_checked rows103 patch103 (by unfold checked; decide +kernel),
    of_checked rows107 patch107 (by unfold checked; decide +kernel),
    of_checked rows111 patch111 (by unfold checked; decide +kernel),
    of_checked rows115 patch115 (by unfold checked; decide +kernel),
    of_checked rows119 patch119 (by unfold checked; decide +kernel),
    of_checked rows123 patch123 (by unfold checked; decide +kernel),
    of_checked rows127 patch127 (by unfold checked; decide +kernel)⟩

private theorem cover (n : ℕ) (lo : 550000000 < n) (hi : n ≤ 1000000000)
    (hr : n % 4 = 3) : represented n := by
  have hl : (List.range 32).map (fun j => 4*j+3) = residues := by decide
  have hm : n % 128 ∈ residues := by
    rw [← hl]
    exact List.mem_map.mpr ⟨n%128/4, List.mem_range.mpr (by omega), by omega⟩
  exact complete _ hm n lo hi hr rfl

end CubeStripsFinal

theorem omaChildProof1 : OMA.R_oeis_a343411_R1_H2_R1_H1_R1_H4_R1.H2 := by
  intro n lo hi hr
  exact CubeStripsFinal.cover n lo hi hr

end

theorem OMA.solution : OMA.R_oeis_a343411_R1_H2_R1_H1_R1.H4 :=
  OMA.R_oeis_a343411_R1_H2_R1_H1_R1_H4_R1.main _root_.omaChildProof0 _root_.omaChildProof1
