import OMAReductions.R_oeis_a359945_R3

-- Credit: @sashaMSU
-- A product of two consecutive integers becomes a square after scaling by four
-- and adding one. For four consecutive integers it suffices to add one.
-- Track the factorial modulo the product of the test primes. Each block
-- certifies the nonresidues and the starting residue of the following block.

private def mods : List ℕ :=
  [45569,46337,49409,49921,50177,51713,57089,57601,58369,59393,
   60161,61441,64513,65537,67073,70657,70913]

private def hit (x p : ℕ) : Bool :=
  (((x % p) ^ 128 % p) ^ (p / 256)) % p == p - 1

private def scan (c z : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, f => f == z
  | n+1, a, f => mods.any (hit (c*f+1)) &&
      scan c z n (a+1) (f*(a+1) % mods.prod)

private theorem goodMod (p : ℕ) (h : p ∈ mods) :
    p.Prime ∧ 2 < p ∧ 2 * 128 * (p / 256) = p-1 := by
  simp [mods] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

private theorem reject {x b : ℕ} (h : mods.any (hit x) = true)
    (e : x ≡ b^2 [MOD mods.prod]) : False := by
  obtain ⟨p,hp,u⟩ := List.any_eq_true.mp h
  obtain ⟨pr,gt,eq⟩ := goodMod p hp
  have r := (Nat.mod_modEq x p).trans (e.of_dvd (List.dvd_prod hp))
  have rr := ((Nat.mod_modEq _ p).trans (r.pow 128)).pow (p / 256)
  rw [← pow_mul, ← pow_mul, ← Nat.mul_assoc, eq] at rr
  unfold hit at u
  rw [beq_iff_eq] at u
  by_cases d : p ∣ b
  · have z := rr.trans ((Nat.modEq_zero_iff_dvd.mpr d).pow (p-1))
    rw [zero_pow (by omega : p-1 ≠ 0)] at z
    unfold Nat.ModEq at z
    rw [u, Nat.zero_mod] at z
    omega
  · have z := rr.trans (Nat.ModEq.pow_card_sub_one_eq_one pr
      (pr.coprime_iff_not_dvd.mpr d).symm)
    unfold Nat.ModEq at z
    rw [u, Nat.mod_eq_of_lt (by omega : 1 < p)] at z
    omega

private theorem advance {c z n a f A b : ℕ}
    (hs : scan c z n a f = true) (e : c*A.factorial+1 = b^2)
    (hf : a ≤ A ∧ f ≡ a.factorial [MOD mods.prod]) :
    a+n ≤ A ∧ z ≡ (a+n).factorial [MOD mods.prod] := by
  induction n generalizing a f with
  | zero =>
    simp only [scan, beq_iff_eq] at hs
    exact hs ▸ hf
  | succ n ih =>
    rw [scan, Bool.and_eq_true] at hs
    have lt : a < A := by
      refine lt_of_le_of_ne hf.1 ?_
      rintro rfl
      exact reject hs.1 (e ▸ (hf.2.mul_left c).add_right 1)
    rw [show a+n.succ = a+1+n by omega]
    apply ih hs.2
    rw [Nat.factorial_succ, Nat.mul_comm f]
    exact ⟨lt, (Nat.mod_modEq _ _).trans (hf.2.mul_left _)⟩

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem noTwoAt4 :
    scan 4 137546172214247864608593205365119470570602484558984098283229547254734200377038160
      2000 4 24 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem noTwoAt2004 :
    scan 4 102763178169948519459688070809356805800530265497309911620928550689684295397124308
      2000 2004 137546172214247864608593205365119470570602484558984098283229547254734200377038160 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem noTwoAt4004 :
    scan 4 393763086933590900395002310707721259008652314402635702451607274423362810569388669
      2000 4004 102763178169948519459688070809356805800530265497309911620928550689684295397124308 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem noTwoAt6004 :
    scan 4 448697757447398425343460698193582278952184714105871493129475348083012481349647706
      2000 6004 393763086933590900395002310707721259008652314402635702451607274423362810569388669 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem noTwoAt8004 :
    scan 4 61067488505692814565524579670444883713276536891138804045181209867689382740318012
      2000 8004 448697757447398425343460698193582278952184714105871493129475348083012481349647706 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem noTwoAt10004 :
    scan 4 437276963074648474212899662401710487851260950162981572140391823779668387562706778
      2000 10004 61067488505692814565524579670444883713276536891138804045181209867689382740318012 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem noTwoAt12004 :
    scan 4 684145844140536724121810641641812888087440312570865862904282900748221338894729487
      2000 12004 437276963074648474212899662401710487851260950162981572140391823779668387562706778 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem noTwoAt14004 :
    scan 4 634712768798358712250422490229215378662336580422196612792627752853756834831874645
      2000 14004 684145844140536724121810641641812888087440312570865862904282900748221338894729487 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem noTwoAt16004 :
    scan 4 641941427332033972119151240172951792943368622565690283580085685547246149804397274
      2000 16004 634712768798358712250422490229215378662336580422196612792627752853756834831874645 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem noTwoAt18004 :
    scan 4 123901221146802849056441051852942743688179598446094099883383220973359666570033011
      2000 18004 641941427332033972119151240172951792943368622565690283580085685547246149804397274 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem noTwoAt20004 :
    scan 4 779317974622821723558014938060671399257075456106469530049858431569397658552193637
      2000 20004 123901221146802849056441051852942743688179598446094099883383220973359666570033011 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem noTwoAt22004 :
    scan 4 462208901162288085049475821330623515896777602736238529548395968173746131252957515
      2000 22004 779317974622821723558014938060671399257075456106469530049858431569397658552193637 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem noTwoAt24004 :
    scan 4 748667723572419647392633479281014906829084541763108052742217327201462687719069179
      2000 24004 462208901162288085049475821330623515896777602736238529548395968173746131252957515 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem noTwoAt26004 :
    scan 4 354871406961731687250407960429415454545356246854385390464068006547195011927677700
      2000 26004 748667723572419647392633479281014906829084541763108052742217327201462687719069179 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem noTwoAt28004 :
    scan 4 760082227762094063725249131735174751142713771036671386150304153769847881423965547
      2000 28004 354871406961731687250407960429415454545356246854385390464068006547195011927677700 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem noTwoAt30004 :
    scan 4 709101995297265425343673472933965756806688630421884236301602178159622946489250474
      2000 30004 760082227762094063725249131735174751142713771036671386150304153769847881423965547 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem noTwoAt32004 :
    scan 4 391295897303551908392896714332574592031127364992261014703521773052405245488048373
      2000 32004 709101995297265425343673472933965756806688630421884236301602178159622946489250474 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem noTwoAt34004 :
    scan 4 22393675918936465419732732386622820380127891891322381963000822547202810145137977
      2000 34004 391295897303551908392896714332574592031127364992261014703521773052405245488048373 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem noTwoAt36004 :
    scan 4 778023905905252852288748934308172749789517722125004340958410171026252435255531962
      2000 36004 22393675918936465419732732386622820380127891891322381963000822547202810145137977 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem noTwoAt38004 :
    scan 4 626925087368052552382808947548316320944020655866650154350318762634793195792101092
      2000 38004 778023905905252852288748934308172749789517722125004340958410171026252435255531962 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem noTwoAt40004 :
    scan 4 253102156254426829590224125825403745136938848806127881067323857898919428503159473
      2000 40004 626925087368052552382808947548316320944020655866650154350318762634793195792101092 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem noTwoAt42004 :
    scan 4 620121053620417953907824285533007044915099869582593614129774679797244570633591357
      2000 42004 253102156254426829590224125825403745136938848806127881067323857898919428503159473 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem noTwoAt44004 :
    scan 4 221742616446845952951565753913093550984865291872867077812955333913089041529074033
      997 44004 620121053620417953907824285533007044915099869582593614129774679797244570633591357 = true := by decide +kernel

private theorem noTwo (A b : ℕ) (lo : 4 ≤ A) (hi : A ≤ 45000)
    (e : 4*A.factorial+1 = b^2) : False := by
  have h0 : 4 ≤ A ∧ 24 ≡ Nat.factorial 4 [MOD mods.prod] := ⟨lo, by decide +kernel⟩
  have h1 := advance noTwoAt4 e h0
  have h2 := advance noTwoAt2004 e h1
  have h3 := advance noTwoAt4004 e h2
  have h4 := advance noTwoAt6004 e h3
  have h5 := advance noTwoAt8004 e h4
  have h6 := advance noTwoAt10004 e h5
  have h7 := advance noTwoAt12004 e h6
  have h8 := advance noTwoAt14004 e h7
  have h9 := advance noTwoAt16004 e h8
  have h10 := advance noTwoAt18004 e h9
  have h11 := advance noTwoAt20004 e h10
  have h12 := advance noTwoAt22004 e h11
  have h13 := advance noTwoAt24004 e h12
  have h14 := advance noTwoAt26004 e h13
  have h15 := advance noTwoAt28004 e h14
  have h16 := advance noTwoAt30004 e h15
  have h17 := advance noTwoAt32004 e h16
  have h18 := advance noTwoAt34004 e h17
  have h19 := advance noTwoAt36004 e h18
  have h20 := advance noTwoAt38004 e h19
  have h21 := advance noTwoAt40004 e h20
  have h22 := advance noTwoAt42004 e h21
  have h23 := advance noTwoAt44004 e h22
  exact (Nat.not_lt_of_le hi) h23.1

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem noFourAt8 :
    scan 1 260083519666178900804995315440792096130940981573666437224605590255443364137636389
      2000 8 40320 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem noFourAt2008 :
    scan 1 559530893449126639543628791135633156735495332620411774333381467428625601019236685
      2000 2008 260083519666178900804995315440792096130940981573666437224605590255443364137636389 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem noFourAt4008 :
    scan 1 745625674535828039415720131774567129400674180102541677157761925381166419163105649
      2000 4008 559530893449126639543628791135633156735495332620411774333381467428625601019236685 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem noFourAt6008 :
    scan 1 349471311482640109956816856506592298067751273121963640576576617650626226748429345
      2000 6008 745625674535828039415720131774567129400674180102541677157761925381166419163105649 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem noFourAt8008 :
    scan 1 651363248103306368619487543535666933631561520825455731372310785510934629138944644
      2000 8008 349471311482640109956816856506592298067751273121963640576576617650626226748429345 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem noFourAt10008 :
    scan 1 454649009141093814926779693753256055917357522278876000184815631812481811786853733
      2000 10008 651363248103306368619487543535666933631561520825455731372310785510934629138944644 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem noFourAt12008 :
    scan 1 663877864448990526859587888181317850850353786192135983517469584903753107698684636
      2000 12008 454649009141093814926779693753256055917357522278876000184815631812481811786853733 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem noFourAt14008 :
    scan 1 719473720630580246945760675651279016212963883619381811148206083676552335767862340
      993 14008 663877864448990526859587888181317850850353786192135983517469584903753107698684636 = true := by decide +kernel

private theorem noFour (A b : ℕ) (lo : 8 ≤ A) (hi : A ≤ 15000)
    (e : 1*A.factorial+1 = b^2) : False := by
  have h0 : 8 ≤ A ∧ 40320 ≡ Nat.factorial 8 [MOD mods.prod] := ⟨lo, by decide +kernel⟩
  have h1 := advance noFourAt8 e h0
  have h2 := advance noFourAt2008 e h1
  have h3 := advance noFourAt4008 e h2
  have h4 := advance noFourAt6008 e h3
  have h5 := advance noFourAt8008 e h4
  have h6 := advance noFourAt10008 e h5
  have h7 := advance noFourAt12008 e h6
  have h8 := advance noFourAt14008 e h7
  exact (Nat.not_lt_of_le hi) h8.1

theorem OMA.solution : OMA.R_oeis_a359945_R3.H3 := by
  intro A B k h hB hk he
  rcases hk with ⟨rfl,ha⟩ | ⟨rfl,ha⟩
  · norm_num [Finset.prod_range_succ] at he
    by_cases h4 : 4 ≤ A
    · apply noTwo A (2*B+3) h4 ha
      rw [he]
      ring
    · interval_cases A <;> norm_num [Nat.factorial] at he <;> nlinarith
  · norm_num [Finset.prod_range_succ] at he
    by_cases h8 : 8 ≤ A
    · apply noFour A (B^2+5*B+5) h8 ha
      rw [he]
      ring
    · interval_cases A <;> norm_num [Nat.factorial] at he <;>
        nlinarith [Nat.pow_le_pow_left hB 2, Nat.pow_le_pow_left hB 3,
          Nat.pow_le_pow_left hB 4]
