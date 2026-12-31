import OMAReductions.R_oeis_a141399_R1_H2_R1_H2_R1

-- Step oeis-a141399.R1.H2.R1.H2.R1.H1
-- Credit: @charlesbreeze
-- Credit: Gemini Neon (Lean extension and repairs), GPT-6 (continued fractions, review and verification)
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/412434
-- Credit: Sudharsan Rajendiran (OEIS statement)
-- Source: https://oeis.org/A141399
-- Credit: @para1lel (reduction to fundamental solutions)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5a1dee04b41f551c86cf0e5c26f7ac44ea1bd0a8/reductions/oeis-a141399.R1.lean
-- Credit: @walterreade (coefficient range)
-- Source: https://lefttosolve.com/r/141562
-- Credit: @walterreade (range refinement to 301..600)
-- Source: https://lefttosolve.com/r/162140

open Pell

namespace PellBound600

private lemma nth_of_count (i p : ℕ) (h : p.Prime) (e : Nat.count Nat.Prime p = i) :
    Nat.nth Nat.Prime i = p := by
  rw [← e, Nat.nth_count h]

set_option maxRecDepth 2048 in
private lemma prime_28 : Nat.nth Nat.Prime 28 = 109 :=
  nth_of_count 28 109 (by decide) (by decide +kernel)

private lemma not_dvd_six_mul_primorial_sq {p : ℕ} (hp : p.Prime) (hgt : 109 < p)
    (hdvd : p ∣ 6 * (OMA.S_oeis_a141399.primorial 29) ^ 2) : False := by
  rcases hp.dvd_mul.mp hdvd with h6 | hsq
  · have := Nat.le_of_dvd (by decide) h6
    omega
  · have hprim : p ∣ OMA.S_oeis_a141399.primorial 29 := hp.dvd_of_dvd_pow hsq
    unfold OMA.S_oeis_a141399.primorial at hprim
    rw [Prime.dvd_finsetProd_iff hp.prime] at hprim
    obtain ⟨i, hi, hpi⟩ := hprim
    have hi28 : i ≤ 28 := by
      have := Finset.mem_range.mp hi
      omega
    have hqi : (Nat.nth Nat.Prime i).Prime := Nat.prime_nth_prime i
    have hle_q : p ≤ Nat.nth Nat.Prime i := Nat.le_of_dvd hqi.pos hpi
    have hmono : Nat.nth Nat.Prime i ≤ Nat.nth Nat.Prime 28 :=
      (Nat.nth_strictMono Nat.infinite_setOfPred_prime).monotone hi28
    rw [prime_28] at hmono
    omega

-- A nontrivial solution bounds the fundamental one from above. A square
-- coefficient cannot have a fundamental solution, so a square root suffices.
-- Primes 421 and 541 exceed the 29th prime (109) and cannot divide 6 * (primorial 29)^2.
private def check : ℕ → List (ℕ × ℕ) → Bool
  | _, [] => true
  | D, (x, y) :: rows =>
    (D == 421 || D == 541 || x*x == D ||
      (1 < x && x < 572990042167693644135641 && x*x == 1 + D*y*y)) &&
      check (D+1) rows

private theorem sound {D : ℕ} (hdvd : D ∣ 6 * (OMA.S_oeis_a141399.primorial 29) ^ 2)
    (u : Solution₁ (D : ℤ)) (hu : IsFundamental u)
    (s : ℕ) (rows : List (ℕ × ℕ)) (lo : s ≤ D) (hi : D < s + rows.length)
    (ok : check s rows = true) : u.x < 572990042167693644135641 := by
  induction rows generalizing s with
  | nil => simp only [List.length_nil, Nat.add_zero] at hi; omega
  | cons pair rows ih =>
    obtain ⟨x, y⟩ := pair
    simp only [List.length_cons] at hi
    simp only [check, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at ok
    rcases Nat.eq_or_lt_of_le lo with heq | h
    · subst s
      rcases ok.1 with ((h421 | h541) | hs) | ⟨⟨hx, hb⟩, he⟩
      · subst h421
        exact (not_dvd_six_mul_primorial_sq (p := 421) (by norm_num) (by omega) hdvd).elim
      · subst h541
        exact (not_dvd_six_mul_primorial_sq (p := 541) (by norm_num) (by omega) hdvd).elim
      · exact (hu.d_nonsquare ⟨(x : ℤ), by exact_mod_cast hs.symm⟩).elim
      · have eqn : (x : ℤ)^2 - (D : ℤ) * (y : ℤ)^2 = 1 := by
          have hz : (x : ℤ) * x = 1 + D * (y : ℤ) * y := by exact_mod_cast he
          rw [sq, sq, hz, mul_assoc (D : ℤ), add_sub_cancel_right]
        let w := Solution₁.mk (d := (D : ℤ)) x y eqn
        have low : 1 < w.x := by
          change 1 < (x : ℤ)
          exact_mod_cast hx
        apply lt_of_le_of_lt (hu.2.2 low)
        change (x : ℤ) < 572990042167693644135641
        exact_mod_cast hb
    · exact ih (s+1) h (by omega) ok.2

-- Rows indexed by D from 301 to 600 (300 pairs total).
-- Continued fractions supply the nonsquare rows, except 421 and 541.
-- Those two rows use (0,0) and a separate proof that D cannot divide the product.
private def witnesses : List (ℕ × ℕ) :=
  [
    [(5883392537695,339113108232),(4276623,246092),(2524,145),(57799,3315),(489,28),(35,2),(88529282,5052633),(351,20),(64202725495,3652365444),(848719,48204),(16883880,957397),(53,3)],
    [(32188120829134849,1819380158564160),(392499,22150),(71,4),(12799,720),(248678907849,13967198980),(107,6),(12901780,722361),(161,9),(215,12),(323,18),(18,1),(18,0)],
    [(649,36),(325,18),(217,12),(163,9),(2376415,131016),(109,6),(2785589801443970,153109862634573),(13447,738),(73,4),(63804373719695,3491219999244),(604,33),(55,3)],
    [(2063810353129713793,112422913565764752),(114243,6214),(97970,5321),(285769,15498),(10626551,575460),(37,2),(130576328,7050459),(10405,561),(6761,364),(17299,930),(641602,34443),(1567,84)],
    [(169648201,9081060),(449,24),(62425,3332),(77617,4137),(10157115393,540608704),(258065,13716),(954809,50676),(500001,26500),(3401,180),(176579805797,9332532726),(360,19),(19,1)],
    [(19,0),(723,38),(362,19),(4954951,259710),(23915529,1251796),(907925,47458),(19019995568,992835687),(1151,60),(8396801,437120),(213859,11118),(1695,88),(12151,630)],
    [(52387849,2712540),(3365,174),(15124,781),(2143295,110532),(233,12),(8749,450),(12941197220540690,664744650125541),(39,2),(1015,52),(164998439999,8442054600),(18768,959),(4801,245)],
    [(95831,4884),(111555,5678),(3482,177),(62809633,3188676),(3287049,166660),(79,4),(7338680,371133),(99,5),(46437143,2342444),(312086396361222451,15722685507826110),(159,8),(199,10)],
    [(838721786045180184649,42094239791738433660),(399,20),(20,1),(20,0),(801,40),(401,20),(669878,33369),(201,10),(161,8),(59468095,2951352),(2663,132),(101,5)],
    [(25052977273092427986049,1238789998647218582160),(81,4),(49730,2453),(103537981567,5100950232),(113399,5580),(24335,1196),(18412804,903849),(5201,255),(85322647,4178268),(33857,1656),(270174970,13198911),(41,2)],
    [(0,0),(7022501,341850),(4607,224),(32080051,1557945),(143649,6968),(88751,4300),(62,3),(1850887,89466),(1524095,73584),(2862251,138030),(151560720,7300423),(1351,65)],
    [(104564907854286695713,5025068784834899736),(125,6),(146,7),(158070671986249,7570212227550),(4599,220),(293,14),(440,21),(21,1),(21,0),(883,42),(442,21),(295,14)],
    [(43468489,2060604),(110166015,5216512),(148,7),(127,6),(71798771299708449,3388393513402120),(19601,924),(46471490,2188257),(1204353,56648),(1653751,77700),(16916040084175685,793909098494766),(64,3),(1025,48)],
    [(6983244756398928218113,326662411570389853632),(22899,1070),(499850,23331),(2535751,118230),(1182351890184201,55067617520620),(43,2),(247512720456368,11502891625161),(9801,455),(15871,736),(938319425,43466808),(1625626,75225),(649,30)],
    [(137215,6336),(1691,78),(7838695,361188),(306917,14127),(87,4),(193549,8890),(57799,2652),(28799,1320),(8777860001,401910600),(1617319577991743,73974475657896),(2989440,136591),(241,11)],
    [(1859131879201,84769117080),(483,22),(22,1),(22,0),(969,44),(485,22),(51906073840568,2352088722477),(243,11),(7592629975,343350596),(1039681,46968),(93628044170,4225374483),(29767,1342)],
    [(935662752649,42140131020),(73035,3286),(89,4),(4620799,207480),(1201887,53912),(179777,8056),(4490,201),(930249,41602),(11242731902975,502288218432),(3832352837,171046278),(24648,1099),(449,20)],
    [(809,36),(45,2),(1351,60),(44757606858751,1985797689600),(313201220822405001,13882400040814700),(271,12),(4188548960,185290497),(665857,29427),(13771351,608020),(4625,204),(17406,767),(16855,742)],
    [(590968985399,25990786260),(2367,104),(14851876,651925),(6499,285),(32961431500035201,1444066532654320),(19603,858),(81810300626,3577314675),(225144199,9835470),(6049,264),(84056091546952933775,3665019757324295532),(528,23),(23,1)],
    [(23,0),(1059,46),(530,23),(2588599,112230),(74859849,3242540),(3678725,159194),(1618804,69987),(145925,6303),(192349463,8300492),(9536081203,411129654),(3970,171),(119071,5124)],
    [(0,0),(4293183,184408),(669337,28724),(2449,105),(1961,84),(701,30),(160177601264642,6848699678673),(6083073,259856),(1766319049,75384660),(30580901,1303974),(8380,357),(47,2)],
    [(624635837407,26562217704),(60756099699,2581279330),(1814,77),(12032115501124999,510275358434250),(27849,1180),(7937,336),(506568295,21425556),(71,3),(522785,22072),(220938497,9319728),(68122,2871),(95,4)],
    [(435259412378569,18311501103948),(95609285,4018758),(2024,85),(143,6),(16760473211643448449,702635588524014320),(191,8),(181124355061630786130,7579818350628982587),(287,12),(383,16),(575,24),(24,1),(24,0)],
    [(1153,48),(577,24),(385,16),(289,12),(152071153975,6308974548),(193,8),(8429543,349116),(145,6),(33281,1376),(33867877212256207699,1399069112058008310),(1907162,78717),(97,4)],
    [(41423166067036218751,1706811823063746000),(5781,238),(165676,6815),(73,3),(721517598849,29629176560),(1098305,45064),(18514,759),(25801741449,1056880510),(463287093751,18961078500),(1574351,64380),(24686379794520,1008658133851),(49,2)]
  ].flatten

set_option maxRecDepth 8192 in
private theorem verified : check 301 witnesses = true ∧ witnesses.length = 300 := by
  decide +kernel

end PellBound600

open PellBound600

theorem OMA.solution : OMA.R_oeis_a141399_R1_H2_R1_H2_R1.H1 := by
  intro D hlo hhi hdvd u hu _ _
  exact sound hdvd u hu 301 witnesses (by omega) (by rw [verified.2]; omega) verified.1
