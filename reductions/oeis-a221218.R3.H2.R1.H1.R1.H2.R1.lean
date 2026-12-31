import OMAReductions.R_oeis_a221218_R3_H2_R1_H1_R1

-- Credit: @PythonProgrammer77
-- Source: https://oeis.org/A221218
-- Uses prime, transition and index lemmas by @planet-poler-egion in the parent reduction.
-- The wider Lucas certificates below adapt that author's rem_val and cert.

/-!
# A certified excursion above 2 times 10^60 for the exceptional start 283

The first two entries are 1847 and 1861. The first 368 transitions
are certified, including the semiprime decisions. At index 369 in the
zero-based convention we encounter a new record. Thus any preperiod N
and period p satisfy N+p > 369.
-/

namespace OMA.R_oeis_a221218_R3_H2_R1_H1_R1_H2_R1
open OMA.S_oeis_a221218 OMA.R_oeis_a221218_R3_H2_R1_H1_R1

theorem remWide (p a e : ℕ) (lt : e < 2^224) :
    (Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → ℕ) (fun _ _ r => r)
      (fun _ prev e a r => if e=0 then r else prev (e/2) (a^2%p) (if e%2=0 then r else a*r%p))) 224 e a 1 % p = ((a : ZMod p) ^ e).val := by
  rw [← ZMod.val_natCast,run_value _ _ _ _ _ lt,Nat.cast_one,mul_one]

/-- Lucas certificates checked using the complete list of prime factors of p-1. -/
theorem certWide {p : ℕ} (a : ℕ) {l : List ℕ} (h : ∀ q ∈ l, Nat.Prime q)
    (v : let R := fun e : ℕ => (Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → ℕ) (fun _ _ r => r)
      (fun _ prev e a r => if e=0 then r else prev (e/2) (a^2%p) (if e%2=0 then r else a*r%p))) 224 e a 1 % p
         (1 < p ∧ p < 2^224) ∧ R (p-1) = 1 ∧ l.prod = p-1 ∧
           l.all (fun q => R ((p-1)/q) != 1) = true) : p.Prime := by
  let R := fun e : ℕ => (Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → ℕ) (fun _ _ r => r)
      (fun _ prev e a r => if e=0 then r else prev (e/2) (a^2%p) (if e%2=0 then r else a*r%p))) 224 e a 1 % p
  change (1 < p ∧ p < 2^224) ∧ R (p-1) = 1 ∧ l.prod = p-1 ∧
           l.all (fun q => R ((p-1)/q) != 1) = true at v
  have lt := v.1
  have ne : NeZero p := ⟨by omega⟩
  have hv : (1 : ZMod p).val = 1 := by
    simpa using ZMod.val_natCast_of_lt (n:=p) (a:=1) lt.1
  have val : ∀ e < 2^224, R e = ((a : ZMod p)^e).val := fun e he => remWide p a e he
  apply lucas_primality p (a : ZMod p)
  · have g := v.2.1
    rw [val _ (lt_of_le_of_lt (Nat.sub_le _ _) lt.2)] at g
    rw [← ZMod.natCast_zmod_val ((a : ZMod p)^(p-1)),g,Nat.cast_one]
  · intro q hq hq' eq
    have m : q ∈ l := inFactors h hq (by rwa [v.2.2.1])
    have d := bne_iff_ne.mp (List.all_eq_true.mp v.2.2.2 q m)
    apply d
    rw [val _ ((Nat.div_le_self _ _).trans_lt (lt_of_le_of_lt (Nat.sub_le _ _) lt.2)),eq,hv]

/-- A Fermat witness can certify a composite cofactor without its full decomposition. -/
lemma witness {p : ℕ} (v : let R := fun e : ℕ => (Nat.rec
    (motive := fun _ => ℕ → ℕ → ℕ → ℕ) (fun _ _ r => r)
    (fun _ prev e a r => if e=0 then r else prev (e/2) (a^2%p)
       (if e%2=0 then r else a*r%p))) 224 e 2 1 % p
    (1 < p ∧ p < 2^224) ∧ 2 % p ≠ 0 ∧ R (p-1) ≠ 1) : ¬ p.Prime := by
  intro hp
  have : Fact (Nat.Prime p) := ⟨hp⟩
  have hn : (2 : ZMod p) ≠ 0 := by
    intro e
    apply v.2.1
    have hh :=
      congrArg ZMod.val (show ((2:ℕ) : ZMod p) = 0 by simpa using e)
    rw [ZMod.val_natCast, ZMod.val_zero] at hh
    exact hh
  apply v.2.2
  exact (remWide p 2 (p-1) ((Nat.sub_le _ _).trans_lt v.1.2)).trans (by
    rw [Nat.cast_ofNat, ZMod.pow_card_sub_one_eq_one hn]
    simpa using ZMod.val_natCast_of_lt (n:=p) (a:=1) v.1.1)

lemma cofactor (x p : ℕ) (h : ¬ (p+2).Prime) :
    f ((x+2)*(p+2)) = (x+2)*(p+2) := by
  apply if_neg
  intro eq
  have l := (Nat.perm_primeFactorsList_mul (show x+2 ≠ 0 by omega)
    (show p+2 ≠ 0 by omega)).length_eq
  rw [List.length_append] at l
  have ha := len_pos x
  have hb := len_pos p
  have hv : (p+2).primeFactorsList.length=1 := by omega
  obtain ⟨q,hq⟩ := List.length_eq_one_iff.mp hv
  have m := Nat.prime_of_mem_primeFactorsList (show q ∈ (p+2).primeFactorsList by simp [hq])
  have hh := Nat.prod_primeFactorsList (show p+2 ≠ 0 by omega)
  rw [hq,List.prod_singleton] at hh
  exact h (hh ▸ m)

theorem nextCount {p q i : ℕ} (h : Nat.count Nat.Prime p = i)
    (hp : p.Prime) (g : p < q ∧ ∀ k : Fin (q-p-1), ¬ Nat.Prime (p+1+k.val)) :
    Nat.count Nat.Prime q = i+1 :=
  (stepCount hp g).trans (congrArg Nat.succ h)

theorem stepRecord {i x y z : ℕ} (s : st 283 i = (x,y) ∧
    ∀ j ≤ i, b 283 j < 2*10^60) (e : f (x+y)=z) (smallY : y < 2*10^60) :
    st 283 (i+1) = (y,z) ∧ ∀ j ≤ i+1, b 283 j < 2*10^60 := by
  have h : st 283 (i+1) = (y,z) := by rw [st,s.1];simp only [e]
  refine ⟨h,?_⟩
  intro j hj
  by_cases eq : j=i+1
  · rw [eq,b,h]
    exact smallY
  · exact s.2 j (by omega)

theorem pr0x : Nat.Prime 9277 := small (by decide +kernel)
theorem pr1x : Nat.Prime 102061 := cert 2 (c p0 (c p0 (c p1 (c p1 (c p1 (c p1 (c p1 (c p1 (c p2 (c p3 z)))))))))) (by decide +kernel)
theorem pr2x : Nat.Prime 55051 := cert 2 (c p0 (c p1 (c p2 (c p2 (c p1a z))))) (by decide +kernel)
theorem pr3x : Nat.Prime 7039 := small (by decide +kernel)
theorem pr4x : Nat.Prime 170189 := cert 2 (c p0 (c p0 (c pA (c pV z)))) (by decide +kernel)
theorem pr5x : Nat.Prime 306349 := cert 2 (c p0 (c p0 (c p1 (c p3 (c p3 (c p1z z)))))) (by decide +kernel)
theorem pr6x : Nat.Prime 21193 := cert 11 (c p0 (c p0 (c p0 (c p1 (c p2s z))))) (by decide +kernel)
theorem pr7x : Nat.Prime 11833 := small (by decide +kernel)
theorem pr8x : Nat.Prime 70999 := cert 11 (c p0 (c p1 (c pr7x z))) (by decide +kernel)
theorem pr9x : Nat.Prime 2797 := small (by decide +kernel)
theorem pr10x : Nat.Prime 615341 := cert 2 (c p0 (c p0 (c p2 (c p4 (c pr9x z))))) (by decide +kernel)
theorem pr11x : Nat.Prime 3076679 := cert 7 (c p0 (c p4 (c pr (c p3r z)))) (by decide +kernel)
theorem pr12x : Nat.Prime 15392219 := cert 2 (c p0 (c pe (c p1b (c p1m z)))) (by decide +kernel)
theorem pr13x : Nat.Prime 808097 := cert 3 (c p0 (c p0 (c p0 (c p0 (c p0 (c ph4 z)))))) (by decide +kernel)
theorem pr14x : Nat.Prime 64647761 := cert 3 (c p0 (c p0 (c p0 (c p0 (c p2 (c pr13x z)))))) (by decide +kernel)
theorem pr15x : Nat.Prime 715361 := cert 3 (c p0 (c p0 (c p0 (c p0 (c p0 (c p2 (c p6 (c pT z)))))))) (by decide +kernel)
theorem pr16x : Nat.Prime 15053 := small (by decide +kernel)
theorem pr17x : Nat.Prime 26734129 := cert 13 (c p0 (c p0 (c p0 (c p0 (c p1 (c pb (c pr16x z))))))) (by decide +kernel)
theorem pr18x : Nat.Prime 2971 := small (by decide +kernel)
theorem pr19x : Nat.Prime 71237 := cert 2 (c p0 (c p0 (c p4 (c p47 z)))) (by decide +kernel)
theorem pr20x : Nat.Prime 1693161017 := cert 3 (c p0 (c p0 (c p0 (c pr18x (c pr19x z))))) (by decide +kernel)
theorem pr21x : Nat.Prime 6427 := small (by decide +kernel)
theorem pr22x : Nat.Prime 387008233 := cert 7 (c p0 (c p0 (c p0 (c p1 (c p5 (c pH (c pr21x z))))))) (by decide +kernel)
theorem pr23x : Nat.Prime 8539 := small (by decide +kernel)
theorem pr24x : Nat.Prime 40627 := cert 2 (c p0 (c p1 (c p1 (c pb (c ph z))))) (by decide +kernel)
theorem pr25x : Nat.Prime 18688421 := cert 2 (c p0 (c p0 (c p2 (c p8 (c pr24x z))))) (by decide +kernel)
theorem pr26x : Nat.Prime 319160853839 := cert 7 (c p0 (c pr23x (c pr25x z))) (by decide +kernel)
theorem pr27x : Nat.Prime 638321707679 := cert 13 (c p0 (c pr26x z)) (by decide +kernel)
theorem pr28x : Nat.Prime 64543261 := cert 2 (c p0 (c p0 (c p1 (c p2 (c pj (c ps (c px z))))))) (by decide +kernel)
theorem pr29x : Nat.Prime 11454234356627 := cert 2 (c p0 (c pn (c p2H (c pr28x z)))) (by decide +kernel)
theorem pr30x : Nat.Prime 11059 := small (by decide +kernel)
theorem pr31x : Nat.Prime 640247 := cert 5 (c p0 (c pA (c p4Y z))) (by decide +kernel)
theorem pr32x : Nat.Prime 11215498651633 := cert 5 (c p0 (c p0 (c p0 (c p0 (c p1 (c p1 (c p4 (c pr30x (c pr31x z))))))))) (by decide +kernel)
theorem pr33x : Nat.Prime 7301341 := cert 2 (c p0 (c p0 (c p1 (c p1 (c p1 (c p1 (c p2 (c p8B z)))))))) (by decide +kernel)
theorem pr34x : Nat.Prime 614188804921 := cert 7 (c p0 (c p0 (c p0 (c p1 (c p2 (c p21 (c pr33x z))))))) (by decide +kernel)
theorem pr35x : Nat.Prime 3233983 := cert 6 (c p0 (c p1 (c pa (c pfa z)))) (by decide +kernel)
theorem pr36x : Nat.Prime 3967259 := cert 2 (c p0 (c p9 (c pk (c p2y z)))) (by decide +kernel)
theorem pr37x : Nat.Prime 7934519 := cert 13 (c p0 (c pr36x z)) (by decide +kernel)
theorem pr38x : Nat.Prime 825189977 := cert 3 (c p0 (c p0 (c p0 (c p5 (c pr37x z))))) (by decide +kernel)
theorem pr39x : Nat.Prime 4987 := small (by decide +kernel)
theorem pr40x : Nat.Prime 42539111 := cert 17 (c p0 (c p2 (c p2m (c pr39x z)))) (by decide +kernel)
theorem pr41x : Nat.Prime 2474566703117827 := cert 2 (c p0 (c p1 (c p1B (c pfm (c pr40x z))))) (by decide +kernel)
theorem pr42x : Nat.Prime 4561 := small (by decide +kernel)
theorem pr43x : Nat.Prime 27367 := cert 3 (c p0 (c p1 (c pr42x z))) (by decide +kernel)
theorem pr44x : Nat.Prime 109469 := cert 2 (c p0 (c p0 (c pr43x z))) (by decide +kernel)
theorem pr45x : Nat.Prime 26491499 := cert 6 (c p0 (c p4 (c p4 (c pr44x z)))) (by decide +kernel)
theorem pr46x : Nat.Prime 1864890848117179 := cert 2 (c p0 (c p1 (c p1 (c p3 (c p21 (c p2e (c pr45x z))))))) (by decide +kernel)
theorem pr47x : Nat.Prime 10501 := small (by decide +kernel)
theorem pr48x : Nat.Prime 203617 := cert 13 (c p0 (c p0 (c p0 (c p0 (c p0 (c p1 (c p1 (c p3 (c pp z))))))))) (by decide +kernel)
theorem pr49x : Nat.Prime 2036171 := cert 2 (c p0 (c p2 (c pr48x z))) (by decide +kernel)
theorem pr50x : Nat.Prime 69034065951604073 := cert 3 (c p0 (c p0 (c p0 (c p4 (c p7 (c p4J (c pr47x (c pr49x z)))))))) (by decide +kernel)
theorem pr51x : Nat.Prime 32353 := cert 15 (c p0 (c p0 (c p0 (c p0 (c p0 (c p1 (c p15 z))))))) (by decide +kernel)
theorem pr52x : Nat.Prime 425506657 := cert 5 (c p0 (c p0 (c p0 (c p0 (c p0 (c p1 (c pw (c pr51x z)))))))) (by decide +kernel)
theorem pr53x : Nat.Prime 2553039943 := cert 6 (c p0 (c p1 (c pr52x z))) (by decide +kernel)
theorem pr54x : Nat.Prime 471281 := cert 3 (c p0 (c p0 (c p0 (c p0 (c p2 (c pd (c pw z))))))) (by decide +kernel)
theorem pr55x : Nat.Prime 11941317979 := cert 2 (c p0 (c p1 (c pc (c pq (c pr54x z))))) (by decide +kernel)
theorem pr56x : Nat.Prime 9907 := small (by decide +kernel)
theorem pr57x : Nat.Prime 16673 := small (by decide +kernel)
theorem pr58x : Nat.Prime 6779 := small (by decide +kernel)
theorem pr59x : Nat.Prime 1484519653 := cert 2 (c p0 (c p0 (c p1 (c p1 (c p3 (c p4 (c pl (c pr58x z)))))))) (by decide +kernel)
theorem pr60x : Nat.Prime 39948753425592967 := cert 3 (c p0 (c p1 (c pU (c pr57x (c pr59x z))))) (by decide +kernel)
theorem pr61x : Nat.Prime 3685699 := cert 3 (c p0 (c p1 (c p1 (c pm (c p5N z))))) (by decide +kernel)
theorem pr62x : Nat.Prime 6841 := small (by decide +kernel)
theorem pr63x : Nat.Prime 23375069976706849 := cert 26 (c p0 (c p0 (c p0 (c p0 (c p0 (c p1 (c p1 (c p1 (c p9 (c pb (c pr62x (c pr61x z)))))))))))) (by decide +kernel)
theorem pr64x : Nat.Prime 735005700347570159957 := cert 2 (c p0 (c p0 (c p3 (c p31 (c pr63x z))))) (by decide +kernel)
theorem pr65x : Nat.Prime 222499 := cert 2 (c p0 (c p1 (c p1 (c pe (c pT z))))) (by decide +kernel)
theorem pr66x : Nat.Prime 1828319 := cert 11 (c p0 (c pa (c pb (c p2e z)))) (by decide +kernel)
theorem pr67x : Nat.Prime 3254393193449 := cert 3 (c p0 (c p0 (c p0 (c pr65x (c pr66x z))))) (by decide +kernel)
theorem pr68x : Nat.Prime 15187 := small (by decide +kernel)
set_option maxHeartbeats 2000000 in
theorem pr69x : Nat.Prime 35280273616683367608587 := cert 5 (c p0 (c ph (c pa3 (c pr68x (c pr67x z))))) (by decide +kernel)
theorem pr70x : Nat.Prime 10170247067 := cert 2 (c p0 (c p3 (c pa (c pr (c p1e (c p1E z)))))) (by decide +kernel)
theorem pr71x : Nat.Prime 282851 := cert 2 (c p0 (c p2 (c p2 (c p9S z)))) (by decide +kernel)
set_option maxHeartbeats 2000000 in
theorem pr72x : Nat.Prime 241816875414350582150317 := cert 6 (c p0 (c p0 (c p1 (c p1 (c p7 (c pg (c p52 (c pr70x (c pr71x z))))))))) (by decide +kernel)
theorem pr73x : Nat.Prime 7211 := small (by decide +kernel)
theorem pr74x : Nat.Prime 562459 := cert 3 (c p0 (c p1 (c p5 (c pr73x z)))) (by decide +kernel)
theorem pr75x : Nat.Prime 15391 := small (by decide +kernel)
theorem pr76x : Nat.Prime 92347 := cert 5 (c p0 (c p1 (c pr75x z))) (by decide +kernel)
theorem pr77x : Nat.Prime 665452483 := cert 2 (c p0 (c p1 (c p3a (c pr76x z)))) (by decide +kernel)
theorem pr78x : Nat.Prime 3992714899 := cert 2 (c p0 (c p1 (c pr77x z))) (by decide +kernel)
theorem pr79x : Nat.Prime 14924768292463 := cert 3 (c p0 (c p1 (c p3 (c pn (c pr78x z))))) (by decide +kernel)
theorem pr80x : Nat.Prime 328344902434187 := cert 2 (c p0 (c p4 (c pr79x z))) (by decide +kernel)
theorem pr81x : Nat.Prime 1125566325544393037 := cert 2 (c p0 (c p0 (c p2n (c pr80x z)))) (by decide +kernel)
theorem pr82x : Nat.Prime 25609 := cert 7 (c p0 (c p0 (c p0 (c p1 (c p4 (c po z)))))) (by decide +kernel)
theorem pr83x : Nat.Prime 44753 := cert 3 (c p0 (c p0 (c p0 (c p0 (c pr9x z))))) (by decide +kernel)
theorem pr84x : Nat.Prime 268519 := cert 6 (c p0 (c p1 (c pr83x z))) (by decide +kernel)
theorem pr85x : Nat.Prime 2685191 := cert 11 (c p0 (c p2 (c pr84x z))) (by decide +kernel)
theorem pr86x : Nat.Prime 70266078089 := cert 3 (c p0 (c p0 (c p0 (c p73 (c pr85x z))))) (by decide +kernel)
set_option maxHeartbeats 2000000 in
theorem pr87x : Nat.Prime 2274425230379686815961 := cert 14 (c p0 (c p0 (c p0 (c p1 (c p1 (c p2 (c p7m (c pr82x (c pr86x z))))))))) (by decide +kernel)
theorem pr88x : Nat.Prime 435763 := cert 2 (c p0 (c p1 (c p1 (c pd (c p1E z))))) (by decide +kernel)
theorem pr89x : Nat.Prime 237691 := cert 2 (c p0 (c p1 (c p1 (c p2 (c p7 (c px z)))))) (by decide +kernel)
theorem pr90x : Nat.Prime 149745331 := cert 7 (c p0 (c p1 (c p1 (c p2 (c p3 (c pr89x z)))))) (by decide +kernel)
set_option maxHeartbeats 2000000 in
theorem pr91x : Nat.Prime 1548834514508964265783769537 := certWide 3 (c p0 (c p0 (c p0 (c p0 (c p0 (c p0 (c p4 (c p3R (c p3U (c pr88x (c peq (c pr90x z)))))))))))) (by decide +kernel)
theorem pr92x : Nat.Prime 6211 := small (by decide +kernel)
theorem pr93x : Nat.Prime 1254623 := cert 5 (c p0 (c pp (c pr92x z))) (by decide +kernel)
theorem pr94x : Nat.Prime 73094335981 := cert 2 (c p0 (c p0 (c p1 (c p2 (c p2D (c pr93x z)))))) (by decide +kernel)
theorem pr95x : Nat.Prime 10513 := small (by decide +kernel)
theorem pr96x : Nat.Prime 36374981 := cert 2 (c p0 (c p0 (c p2 (c pD (c pr95x z))))) (by decide +kernel)
theorem pr97x : Nat.Prime 50087 := cert 5 (c p0 (c pl (c p13 z))) (by decide +kernel)
theorem pr98x : Nat.Prime 26191830968036473 := cert 7 (c p0 (c p0 (c p0 (c p1 (c p1K (c pr97x (c pr96x z))))))) (by decide +kernel)
theorem pr99x : Nat.Prime 32917 := cert 2 (c p0 (c p0 (c p1 (c p5 (c pK z))))) (by decide +kernel)
theorem pr100x : Nat.Prime 74561 := cert 3 (c p0 (c p0 (c p0 (c p0 (c p0 (c p0 (c p2 (c pO z)))))))) (by decide +kernel)
theorem pr101x : Nat.Prime 881233 := cert 7 (c p0 (c p0 (c p0 (c p0 (c p1 (c p4 (c p4e z))))))) (by decide +kernel)
theorem pr102x : Nat.Prime 7853 := small (by decide +kernel)
theorem pr103x : Nat.Prime 60185393 := cert 3 (c p0 (c p0 (c p0 (c p0 (c p1t (c pr102x z)))))) (by decide +kernel)
set_option maxHeartbeats 2000000 in
theorem pr104x : Nat.Prime 1629261491652714814109 := cert 2 (c p0 (c p0 (c pq (c pr100x (c pr101x (c pr103x z)))))) (by decide +kernel)
set_option maxHeartbeats 2000000 in
theorem pr105x : Nat.Prime 3539606434368339293377712899 := certWide 3 (c p0 (c p1 (c p4 (c pr99x (c pr104x z))))) (by decide +kernel)
theorem pr106x : Nat.Prime 29989 := cert 2 (c p0 (c p0 (c p1 (c p1 (c p3 (c p3 (c p6 z))))))) (by decide +kernel)
theorem pr107x : Nat.Prime 1894283 := cert 2 (c p0 (c p5 (c pc (c p4q z)))) (by decide +kernel)
theorem pr108x : Nat.Prime 136139 := cert 2 (c p0 (c pd (c p41 z))) (by decide +kernel)
theorem pr109x : Nat.Prime 140767727 := cert 5 (c p0 (c p4 (c pe (c pr108x z)))) (by decide +kernel)
theorem pr110x : Nat.Prime 72883 := cert 3 (c p0 (c p1 (c p1 (c p88 z)))) (by decide +kernel)
theorem pr111x : Nat.Prime 728831 := cert 11 (c p0 (c p2 (c pr110x z))) (by decide +kernel)
theorem pr112x : Nat.Prime 1457663 := cert 5 (c p0 (c pr111x z)) (by decide +kernel)
set_option maxHeartbeats 2000000 in
theorem pr113x : Nat.Prime 373921263044307603832247 := cert 5 (c p0 (c p5 (c pb (c pr107x (c pr112x (c pr109x z)))))) (by decide +kernel)
set_option maxHeartbeats 2000000 in
theorem pr114x : Nat.Prime 2915516436933292590144566373581 := certWide 2 (c p0 (c p0 (c p2 (c p5 (c pr106x (c pr113x z)))))) (by decide +kernel)
theorem pr115x : Nat.Prime 2223442367 := cert 5 (c p0 (c pd (c p6K (c pbX z)))) (by decide +kernel)
theorem pr116x : Nat.Prime 6719 := small (by decide +kernel)
theorem pr117x : Nat.Prime 33877199 := cert 11 (c p0 (c p5R (c pr116x z))) (by decide +kernel)
theorem pr118x : Nat.Prime 69497515397347 := cert 2 (c p0 (c p1 (c pF (c p4F (c pr117x z))))) (by decide +kernel)
theorem pr119x : Nat.Prime 18056705455507902847 := cert 3 (c p0 (c p1 (c p5 (c p7a (c pr118x z))))) (by decide +kernel)
set_option maxHeartbeats 2000000 in
theorem pr120x : Nat.Prime 17625655782874018190236417 := certWide 5 (c p0 (c p0 (c p0 (c p0 (c p0 (c p0 (c p0 (c p0 (c p1 (c pa (c pc (c pr119x z)))))))))))) (by decide +kernel)
theorem pr121x : Nat.Prime 70752193 := cert 5 (c p0 (c p0 (c p0 (c p0 (c p0 (c p0 (c p1 (c p3 (c ph (c p2p z)))))))))) (by decide +kernel)
theorem pr122x : Nat.Prime 436498093 := cert 2 (c p0 (c p0 (c p1 (c p1 (c p1 (c p3L (c p6h z))))))) (by decide +kernel)
theorem pr123x : Nat.Prime 16709605323037651 := cert 10 (c p0 (c p1 (c p1 (c p2 (c p2 (c po (c p2q (c pr122x z)))))))) (by decide +kernel)
theorem pr124x : Nat.Prime 965079965037362571157 := cert 2 (c p0 (c p0 (c p1 (c p91 (c pr123x z))))) (by decide +kernel)
set_option maxHeartbeats 2000000 in
theorem pr125x : Nat.Prime 2201942584235010991808919635362649 := certWide 3 (c p0 (c p0 (c p0 (c p9 (c px (c pr121x (c pr124x z))))))) (by decide +kernel)
theorem pr126x : Nat.Prime 47491 := cert 2 (c p0 (c p1 (c p2 (c p41 z)))) (by decide +kernel)
theorem pr127x : Nat.Prime 92863 := cert 6 (c p0 (c p1 (c p1 (c p3 (c p4 (c pi z)))))) (by decide +kernel)
theorem pr128x : Nat.Prime 26460940399 := cert 6 (c p0 (c p1 (c pr127x (c pr126x z)))) (by decide +kernel)
theorem pr129x : Nat.Prime 56857892760470453 := cert 2 (c p0 (c p0 (c p3 (c p3 (c p7 (c p1H (c pr128x z))))))) (by decide +kernel)
theorem pr130x : Nat.Prime 3337177 := cert 5 (c p0 (c p0 (c p0 (c p1 (c pK (c p1V z)))))) (by decide +kernel)
theorem pr131x : Nat.Prime 120138373 := cert 5 (c p0 (c p0 (c p1 (c p1 (c pr130x z))))) (by decide +kernel)
theorem pr132x : Nat.Prime 1168059988374007 := cert 5 (c p0 (c p1 (c p3 (c p5 (c pfj (c pr131x z)))))) (by decide +kernel)
theorem pr133x : Nat.Prime 14483943855837686801 := cert 3 (c p0 (c p0 (c p0 (c p0 (c p2 (c p2 (c pa (c pr132x z)))))))) (by decide +kernel)
theorem pr134x : Nat.Prime 3347 := small (by decide +kernel)
theorem pr135x : Nat.Prime 31307 := cert 2 (c p0 (c p4 (c p3B z))) (by decide +kernel)
theorem pr136x : Nat.Prime 130738033 := cert 7 (c p0 (c p0 (c p0 (c p0 (c p1 (c p1 (c p9 (c pr135x z)))))))) (by decide +kernel)
theorem pr137x : Nat.Prime 4431234890503 := cert 6 (c p0 (c p1 (c p1 (c p3 (c pU (c pr136x z)))))) (by decide +kernel)
theorem pr138x : Nat.Prime 92189 := cert 2 (c p0 (c p0 (c p7 (c p3b z)))) (by decide +kernel)
theorem pr139x : Nat.Prime 18253423 := cert 3 (c p0 (c p1 (c p1 (c p4 (c pr138x z))))) (by decide +kernel)
set_option maxHeartbeats 2000000 in
theorem pr140x : Nat.Prime 6095496420814021692960924037 := certWide 6 (c p0 (c p0 (c p1 (c p1 (c p3 (c p3 (c p3 (c p6 (c p19 (c pr139x (c pr137x z))))))))))) (by decide +kernel)
set_option maxHeartbeats 2000000 in
theorem pr141x : Nat.Prime 4250352459514457519341281883441626227 := certWide 2 (c p0 (c p3 (c p8 (c p1T (c pr134x (c pr140x z)))))) (by decide +kernel)
theorem pr142x : Nat.Prime 66553 := cert 10 (c p0 (c p0 (c p0 (c p1 (c pe (c pg z)))))) (by decide +kernel)
theorem pr143x : Nat.Prime 4791817 := cert 5 (c p0 (c p0 (c p0 (c p1 (c p1 (c pr142x z)))))) (by decide +kernel)
theorem pr144x : Nat.Prime 13841 := small (by decide +kernel)
theorem pr145x : Nat.Prime 78954157489 := cert 19 (c p0 (c p0 (c p0 (c p0 (c p1 (c p8 (c pr144x (c p9o z)))))))) (by decide +kernel)
set_option maxHeartbeats 2000000 in
theorem pr146x : Nat.Prime 881031389236106968068283 := cert 5 (c p0 (c p1 (c p1 (c pf (c p5K (c pr143x (c pr145x z))))))) (by decide +kernel)
theorem pr147x : Nat.Prime 32233 := cert 5 (c p0 (c p0 (c p0 (c p1 (c p6 (c pl z)))))) (by decide +kernel)
theorem pr148x : Nat.Prime 43321153 := cert 5 (c p0 (c p0 (c p0 (c p0 (c p0 (c p0 (c p1 (c p3 (c pr147x z))))))))) (by decide +kernel)
theorem pr149x : Nat.Prime 4229 := small (by decide +kernel)
theorem pr150x : Nat.Prime 2292119 := cert 7 (c p0 (c pV (c pr149x z))) (by decide +kernel)
theorem pr151x : Nat.Prime 18336953 := cert 3 (c p0 (c p0 (c p0 (c pr150x z)))) (by decide +kernel)
theorem pr152x : Nat.Prime 36673907 := cert 2 (c p0 (c pr151x z)) (by decide +kernel)
set_option maxHeartbeats 2000000 in
theorem pr153x : Nat.Prime 8398463098053916194699115667637675169159 := certWide 3 (c p0 (c p1 (c pr152x (c pr148x (c pr146x z))))) (by decide +kernel)
theorem pr154x : Nat.Prime 240047 := cert 5 (c p0 (c p7 (c paz z))) (by decide +kernel)
theorem pr155x : Nat.Prime 2758140031 := cert 11 (c p0 (c p1 (c p2 (c p1d (c pr154x z))))) (by decide +kernel)
theorem pr156x : Nat.Prime 4611610131833 := cert 3 (c p0 (c p0 (c p0 (c p4 (c p7 (c pr155x z)))))) (by decide +kernel)
theorem pr157x : Nat.Prime 1314671 := cert 7 (c p0 (c p2 (c p3 (c p3 (c p69 z))))) (by decide +kernel)
theorem pr158x : Nat.Prime 22013 := cert 2 (c p0 (c p0 (c p9I z))) (by decide +kernel)
theorem pr159x : Nat.Prime 49445881 := cert 19 (c p0 (c p0 (c p0 (c p1 (c p2 (c p4 (c pe (c p2e z)))))))) (by decide +kernel)
theorem pr160x : Nat.Prime 890025859 := cert 2 (c p0 (c p1 (c p1 (c pr159x z)))) (by decide +kernel)
theorem pr161x : Nat.Prime 213606206161 := cert 7 (c p0 (c p0 (c p0 (c p0 (c p1 (c p2 (c pr160x z))))))) (by decide +kernel)
theorem pr162x : Nat.Prime 105094253431213 := cert 2 (c p0 (c p0 (c p1 (c pc (c pr161x z))))) (by decide +kernel)
theorem pr163x : Nat.Prime 4626879601562583539 := cert 2 (c p0 (c pr158x (c pr162x z))) (by decide +kernel)
set_option maxHeartbeats 2000000 in
theorem pr164x : Nat.Prime 863286609132807484565118545819 := certWide 2 (c p0 (c p4 (c paD (c pr157x (c pr163x z))))) (by decide +kernel)
theorem pr165x : Nat.Prime 13267 := small (by decide +kernel)
theorem pr166x : Nat.Prime 398011 := cert 3 (c p0 (c p1 (c p2 (c pr165x z)))) (by decide +kernel)
theorem pr167x : Nat.Prime 12710879297 := cert 3 (c p0 (c p0 (c p0 (c p0 (c p0 (c p0 (c p1w (c pr166x z)))))))) (by decide +kernel)
theorem pr168x : Nat.Prime 584873 := cert 3 (c p0 (c p0 (c p0 (c p9 (c p5R z))))) (by decide +kernel)
theorem pr169x : Nat.Prime 20117 := small (by decide +kernel)
theorem pr170x : Nat.Prime 1971467 := cert 2 (c p0 (c p3 (c p3 (c pr169x z)))) (by decide +kernel)
theorem pr171x : Nat.Prime 98573351 := cert 7 (c p0 (c p2 (c p2 (c pr170x z)))) (by decide +kernel)
theorem pr172x : Nat.Prime 23657604241 := cert 14 (c p0 (c p0 (c p0 (c p0 (c p1 (c p2 (c pr171x z))))))) (by decide +kernel)
theorem pr173x : Nat.Prime 78212039620747 := cert 2 (c p0 (c p1 (c p7 (c p9 (c pr172x z))))) (by decide +kernel)
theorem pr174x : Nat.Prime 32401 := cert 7 (c p0 (c p0 (c p0 (c p0 (c p1 (c p1 (c p1 (c p1 (c p2 (c p2 z)))))))))) (by decide +kernel)
theorem pr175x : Nat.Prime 907229 := cert 2 (c p0 (c p0 (c p3 (c pr174x z)))) (by decide +kernel)
theorem pr176x : Nat.Prime 141912460986181360127 := cert 5 (c p0 (c pr175x (c pr173x z))) (by decide +kernel)
set_option maxHeartbeats 2000000 in
theorem pr177x : Nat.Prime 27754992939755832687707303997664337 := certWide 3 (c p0 (c p0 (c p0 (c p0 (c p1s (c pr83x (c pr168x (c pr176x z)))))))) (by decide +kernel)
theorem pr178x : Nat.Prime 2826727 := cert 3 (c p0 (c p1 (c p3 (c p6 (c pb (c pr z)))))) (by decide +kernel)
theorem pr179x : Nat.Prime 986395166464063 := cert 3 (c p0 (c p1 (c px (c pX (c p3O (c pr178x z)))))) (by decide +kernel)
theorem pr180x : Nat.Prime 2566481 := cert 3 (c p0 (c p0 (c p0 (c p0 (c p2 (c p3 (c p8I z))))))) (by decide +kernel)
theorem pr181x : Nat.Prime 46196659 := cert 2 (c p0 (c p1 (c p1 (c pr180x z)))) (by decide +kernel)
theorem pr182x : Nat.Prime 19423 := small (by decide +kernel)
theorem pr183x : Nat.Prime 116539 := cert 2 (c p0 (c p1 (c pr182x z))) (by decide +kernel)
theorem pr184x : Nat.Prime 112820473589 := cert 2 (c p0 (c p0 (c pc (c pa9 (c pr183x z))))) (by decide +kernel)
theorem pr185x : Nat.Prime 38047 := cert 3 (c p0 (c p1 (c p6 (c p1b z)))) (by decide +kernel)
theorem pr186x : Nat.Prime 152189 := cert 2 (c p0 (c p0 (c pr185x z))) (by decide +kernel)
set_option maxHeartbeats 2000000 in
theorem pr187x : Nat.Prime 33314326687133484461764639 := certWide 6 (c p0 (c p1 (c p3 (c pr186x (c pr181x (c pr184x z)))))) (by decide +kernel)
set_option maxHeartbeats 2000000 in
theorem pr188x : Nat.Prime 19673575739126556447988336973617 := certWide 5 (c p0 (c p0 (c p0 (c p0 (c p1 (c p1 (c p1 (c p3w (c pr187x z))))))))) (by decide +kernel)
theorem pr189x : Nat.Prime 2130241 := cert 17 (c p0 (c p0 (c p0 (c p0 (c p0 (c p0 (c p1 (c p2 (c p3 (c p13 z)))))))))) (by decide +kernel)
theorem pr190x : Nat.Prime 439894766501 := cert 3 (c p0 (c p0 (c p2 (c p2 (c p2 (c p3 (c pg (c pr189x z)))))))) (by decide +kernel)
theorem pr191x : Nat.Prime 7104563 := cert 2 (c p0 (c p8 (c pc (c p7L z)))) (by decide +kernel)
theorem pr192x : Nat.Prime 3120295651349 := cert 3 (c p0 (c p0 (c pg (c p4z (c pr191x z))))) (by decide +kernel)
theorem pr193x : Nat.Prime 5671553 := cert 3 (c p0 (c p0 (c p0 (c p0 (c p0 (c p0 (c p0 (c pg (c p28 z))))))))) (by decide +kernel)
theorem pr194x : Nat.Prime 11343107 := cert 2 (c p0 (c pr193x z)) (by decide +kernel)
theorem pr195x : Nat.Prime 14723352887 := cert 5 (c p0 (c p4 (c pg (c pr194x z)))) (by decide +kernel)
set_option maxHeartbeats 2000000 in
theorem pr196x : Nat.Prime 18643955342463023159054745787 := certWide 2 (c p0 (c p1 (c pP (c pY (c pr195x (c pr192x z)))))) (by decide +kernel)
set_option maxHeartbeats 2000000 in
theorem pr197x : Nat.Prime 22750623631745236656148787276847124507090139 := certWide 2 (c p0 (c p7 (c pk (c pr190x (c pr196x z))))) (by decide +kernel)
theorem pr198x : Nat.Prime 25147 := cert 2 (c p0 (c p1 (c p1 (c p4 (c pu z))))) (by decide +kernel)
theorem pr199x : Nat.Prime 9153509 := cert 3 (c p0 (c p0 (c p3 (c p5 (c pr198x z))))) (by decide +kernel)
theorem pr200x : Nat.Prime 653819 := cert 2 (c p0 (c p4 (c pt (c pT z)))) (by decide +kernel)
theorem pr201x : Nat.Prime 1690898851973 := cert 2 (c p0 (c p0 (c p4 (c pf (c p2Z (c pr200x z)))))) (by decide +kernel)
theorem pr202x : Nat.Prime 149671315328437232591 := cert 7 (c p0 (c p2 (c p5 (c p9 (c pf (c p1n (c pr201x z))))))) (by decide +kernel)
theorem pr203x : Nat.Prime 10037 := small (by decide +kernel)
theorem pr204x : Nat.Prime 3761 := small (by decide +kernel)
theorem pr205x : Nat.Prime 119171047 := cert 5 (c p0 (c p1 (c p9u (c pr204x z)))) (by decide +kernel)
theorem pr206x : Nat.Prime 845876091607 := cert 3 (c p0 (c p1 (c p3 (c p5 (c p5 (c pr205x z)))))) (by decide +kernel)
set_option maxHeartbeats 2000000 in
theorem pr207x : Nat.Prime 20354364090513434268720190597865712812843 := certWide 2 (c p0 (c pbF (c pr203x (c pr206x (c pr202x z))))) (by decide +kernel)
set_option maxHeartbeats 2000000 in
theorem pr208x : Nat.Prime 353996324294403916879313497926630447745170060565301 := certWide 3 (c p0 (c p0 (c p2 (c p2 (c p7 (c pr199x (c pr207x z))))))) (by decide +kernel)
theorem pr209x : Nat.Prime 6521 := small (by decide +kernel)
theorem pr210x : Nat.Prime 39960689 := cert 3 (c p0 (c p0 (c p0 (c p0 (c p1d (c pr209x z)))))) (by decide +kernel)
theorem pr211x : Nat.Prime 3535841 := cert 3 (c p0 (c p0 (c p0 (c p0 (c p0 (c p2 (c p3 (c p3 (c p4 (c pc z)))))))))) (by decide +kernel)
theorem pr212x : Nat.Prime 5332048229 := cert 2 (c p0 (c p0 (c p5 (c p9 (c pr211x z))))) (by decide +kernel)
theorem pr213x : Nat.Prime 104707 := cert 2 (c p0 (c p1 (c p1 (c p1 (c p3 (c pW z)))))) (by decide +kernel)
theorem pr214x : Nat.Prime 240318689879 := cert 7 (c p0 (c p14 (c p7i (c pr213x z)))) (by decide +kernel)
set_option maxHeartbeats 2000000 in
theorem pr215x : Nat.Prime 38441725342947665228731 := cert 2 (c p0 (c p1 (c p2 (c pr212x (c pr214x z))))) (by decide +kernel)
set_option maxHeartbeats 2000000 in
theorem pr216x : Nat.Prime 1035581485246765781806123494077 := certWide 3 (c p0 (c p0 (c p3 (c p1q (c p53 (c pr215x z)))))) (by decide +kernel)
theorem pr217x : Nat.Prime 911527 := cert 5 (c p0 (c p1 (c p3 (c p4 (c p4N z))))) (by decide +kernel)
set_option maxHeartbeats 2000000 in
theorem pr218x : Nat.Prime 39646340349106204257280393867792074319 := certWide 6 (c p0 (c p1 (c p3 (c pr217x (c pr216x z))))) (by decide +kernel)
theorem pr219x : Nat.Prime 25243 := cert 2 (c p0 (c p1 (c p3 (c p1L z)))) (by decide +kernel)
theorem pr220x : Nat.Prime 9390397 := cert 2 (c p0 (c p0 (c p1 (c pa (c pr219x z))))) (by decide +kernel)
set_option maxHeartbeats 2000000 in
theorem pr221x : Nat.Prime 42441615804175747257840646415782372409216269303 := certWide 3 (c p0 (c p1 (c p7 (c pr220x (c pr218x z))))) (by decide +kernel)
theorem pr222x : Nat.Prime 232801 := cert 22 (c p0 (c p0 (c p0 (c p0 (c p0 (c p1 (c p2 (c p2 (c po z))))))))) (by decide +kernel)
theorem pr223x : Nat.Prime 10687893911 := cert 7 (c p0 (c p2 (c p8J (c pr222x z)))) (by decide +kernel)
theorem pr224x : Nat.Prime 19489 := small (by decide +kernel)
theorem pr225x : Nat.Prime 16898509 := cert 10 (c p0 (c p0 (c p1 (c p1 (c p4 (c px (c p10 z))))))) (by decide +kernel)
theorem pr226x : Nat.Prime 99870188191 := cert 3 (c p0 (c p1 (c p2 (c pI (c pr225x z))))) (by decide +kernel)
theorem pr227x : Nat.Prime 998701881911 := cert 13 (c p0 (c p2 (c pr226x z))) (by decide +kernel)
theorem pr228x : Nat.Prime 350346617578142623 := cert 3 (c p0 (c p1 (c p1 (c pr224x (c pr227x z))))) (by decide +kernel)
set_option maxHeartbeats 2000000 in
theorem pr229x : Nat.Prime 8275273132463856196583303502131 := certWide 2 (c p0 (c p2 (c p5 (c p6 (c pr223x (c pr228x z)))))) (by decide +kernel)
theorem pr230x : Nat.Prime 11447 := small (by decide +kernel)
theorem pr231x : Nat.Prime 23557927 := cert 3 (c p0 (c p1 (c p3 (c p3 (c p3 (c pr230x z)))))) (by decide +kernel)
theorem pr232x : Nat.Prime 11852134421263 := cert 3 (c p0 (c p1 (c pj (c p37 (c pr231x z))))) (by decide +kernel)
theorem pr233x : Nat.Prime 15289 := small (by decide +kernel)
set_option maxHeartbeats 2000000 in
theorem pr234x : Nat.Prime 11351911461260462178523 := cert 2 (c p0 (c p1 (c pf (c pI (c pr233x (c pr232x z)))))) (by decide +kernel)
set_option maxHeartbeats 2000000 in
theorem pr235x : Nat.Prime 1571619009259393823583037243142448398456913189138960942491 := certWide 2 (c p0 (c p2 (c p3 (c pP (c pr234x (c pr229x z)))))) (by decide +kernel)

theorem cnt0 : Nat.count Nat.Prime 2 = 0 := by decide +kernel
theorem cnt1 : Nat.count Nat.Prime 3 = 1 := nextCount cnt0 p0 (by decide +kernel)
theorem cnt2 : Nat.count Nat.Prime 5 = 2 := nextCount cnt1 p1 (by decide +kernel)
theorem cnt3 : Nat.count Nat.Prime 7 = 3 := nextCount cnt2 p2 (by decide +kernel)
theorem cnt4 : Nat.count Nat.Prime 11 = 4 := nextCount cnt3 p3 (by decide +kernel)
theorem cnt5 : Nat.count Nat.Prime 13 = 5 := nextCount cnt4 p4 (by decide +kernel)
theorem cnt6 : Nat.count Nat.Prime 17 = 6 := nextCount cnt5 p5 (by decide +kernel)
theorem cnt7 : Nat.count Nat.Prime 19 = 7 := nextCount cnt6 p6 (by decide +kernel)
theorem cnt8 : Nat.count Nat.Prime 23 = 8 := nextCount cnt7 p7 (by decide +kernel)
theorem cnt9 : Nat.count Nat.Prime 29 = 9 := nextCount cnt8 p8 (by decide +kernel)
theorem cnt10 : Nat.count Nat.Prime 31 = 10 := nextCount cnt9 p9 (by decide +kernel)
theorem cnt11 : Nat.count Nat.Prime 37 = 11 := nextCount cnt10 pa (by decide +kernel)
theorem cnt12 : Nat.count Nat.Prime 41 = 12 := nextCount cnt11 pb (by decide +kernel)
theorem cnt13 : Nat.count Nat.Prime 43 = 13 := nextCount cnt12 pc (by decide +kernel)
theorem cnt14 : Nat.count Nat.Prime 47 = 14 := nextCount cnt13 pd (by decide +kernel)
theorem cnt15 : Nat.count Nat.Prime 53 = 15 := nextCount cnt14 pe (by decide +kernel)
theorem cnt16 : Nat.count Nat.Prime 59 = 16 := nextCount cnt15 pf (by decide +kernel)
theorem cnt17 : Nat.count Nat.Prime 61 = 17 := nextCount cnt16 pg (by decide +kernel)
theorem cnt18 : Nat.count Nat.Prime 67 = 18 := nextCount cnt17 ph (by decide +kernel)
theorem cnt19 : Nat.count Nat.Prime 71 = 19 := nextCount cnt18 pi (by decide +kernel)
theorem cnt20 : Nat.count Nat.Prime 73 = 20 := nextCount cnt19 pj (by decide +kernel)
theorem cnt21 : Nat.count Nat.Prime 79 = 21 := nextCount cnt20 pk (by decide +kernel)
theorem cnt22 : Nat.count Nat.Prime 83 = 22 := nextCount cnt21 pl (by decide +kernel)
theorem cnt23 : Nat.count Nat.Prime 89 = 23 := nextCount cnt22 pm (by decide +kernel)
theorem cnt24 : Nat.count Nat.Prime 97 = 24 := nextCount cnt23 pn (by decide +kernel)
theorem cnt25 : Nat.count Nat.Prime 101 = 25 := nextCount cnt24 po (by decide +kernel)
theorem cnt26 : Nat.count Nat.Prime 103 = 26 := nextCount cnt25 pp (by decide +kernel)
theorem cnt27 : Nat.count Nat.Prime 107 = 27 := nextCount cnt26 pq (by decide +kernel)
theorem cnt28 : Nat.count Nat.Prime 109 = 28 := nextCount cnt27 pr (by decide +kernel)
theorem cnt29 : Nat.count Nat.Prime 113 = 29 := nextCount cnt28 ps (by decide +kernel)
theorem cnt30 : Nat.count Nat.Prime 127 = 30 := nextCount cnt29 pt (by decide +kernel)
theorem cnt31 : Nat.count Nat.Prime 131 = 31 := nextCount cnt30 pu (by decide +kernel)
theorem cnt32 : Nat.count Nat.Prime 137 = 32 := nextCount cnt31 pv (by decide +kernel)
theorem cnt33 : Nat.count Nat.Prime 139 = 33 := nextCount cnt32 pw (by decide +kernel)
theorem cnt34 : Nat.count Nat.Prime 149 = 34 := nextCount cnt33 px (by decide +kernel)
theorem cnt35 : Nat.count Nat.Prime 151 = 35 := nextCount cnt34 py (largeGap (by decide +kernel))
theorem cnt36 : Nat.count Nat.Prime 157 = 36 := nextCount cnt35 pz (largeGap (by decide +kernel))
theorem cnt37 : Nat.count Nat.Prime 163 = 37 := nextCount cnt36 pA (largeGap (by decide +kernel))
theorem cnt38 : Nat.count Nat.Prime 167 = 38 := nextCount cnt37 pB (largeGap (by decide +kernel))
theorem cnt39 : Nat.count Nat.Prime 173 = 39 := nextCount cnt38 pC (largeGap (by decide +kernel))
theorem cnt40 : Nat.count Nat.Prime 179 = 40 := nextCount cnt39 pD (largeGap (by decide +kernel))
theorem cnt41 : Nat.count Nat.Prime 181 = 41 := nextCount cnt40 pE (largeGap (by decide +kernel))
theorem cnt42 : Nat.count Nat.Prime 191 = 42 := nextCount cnt41 pF (largeGap (by decide +kernel))
theorem cnt43 : Nat.count Nat.Prime 193 = 43 := nextCount cnt42 pG (largeGap (by decide +kernel))
theorem cnt44 : Nat.count Nat.Prime 197 = 44 := nextCount cnt43 pH (largeGap (by decide +kernel))
theorem cnt45 : Nat.count Nat.Prime 199 = 45 := nextCount cnt44 pI (largeGap (by decide +kernel))
theorem cnt46 : Nat.count Nat.Prime 211 = 46 := nextCount cnt45 pJ (largeGap (by decide +kernel))
theorem cnt47 : Nat.count Nat.Prime 223 = 47 := nextCount cnt46 pK (largeGap (by decide +kernel))
theorem cnt48 : Nat.count Nat.Prime 227 = 48 := nextCount cnt47 pL (largeGap (by decide +kernel))
theorem cnt49 : Nat.count Nat.Prime 229 = 49 := nextCount cnt48 pM (largeGap (by decide +kernel))
theorem cnt50 : Nat.count Nat.Prime 233 = 50 := nextCount cnt49 pN (largeGap (by decide +kernel))
theorem cnt51 : Nat.count Nat.Prime 239 = 51 := nextCount cnt50 pO (largeGap (by decide +kernel))
theorem cnt52 : Nat.count Nat.Prime 241 = 52 := nextCount cnt51 pP (largeGap (by decide +kernel))
theorem cnt53 : Nat.count Nat.Prime 251 = 53 := nextCount cnt52 pQ (largeGap (by decide +kernel))
theorem cnt54 : Nat.count Nat.Prime 257 = 54 := nextCount cnt53 pR (largeGap (by decide +kernel))
theorem cnt55 : Nat.count Nat.Prime 263 = 55 := nextCount cnt54 pS (largeGap (by decide +kernel))
theorem cnt56 : Nat.count Nat.Prime 269 = 56 := nextCount cnt55 pT (largeGap (by decide +kernel))
theorem cnt57 : Nat.count Nat.Prime 271 = 57 := nextCount cnt56 pU (largeGap (by decide +kernel))
theorem cnt58 : Nat.count Nat.Prime 277 = 58 := nextCount cnt57 pV (largeGap (by decide +kernel))
theorem cnt59 : Nat.count Nat.Prime 281 = 59 := nextCount cnt58 pW (largeGap (by decide +kernel))
theorem cnt60 : Nat.count Nat.Prime 283 = 60 := nextCount cnt59 pX (largeGap (by decide +kernel))
theorem cnt61 : Nat.count Nat.Prime 293 = 61 := nextCount cnt60 pY (largeGap (by decide +kernel))
theorem cnt62 : Nat.count Nat.Prime 307 = 62 := nextCount cnt61 pZ (largeGap (by decide +kernel))
theorem cnt63 : Nat.count Nat.Prime 311 = 63 := nextCount cnt62 p10 (largeGap (by decide +kernel))
theorem cnt64 : Nat.count Nat.Prime 313 = 64 := nextCount cnt63 p11 (largeGap (by decide +kernel))
theorem cnt65 : Nat.count Nat.Prime 317 = 65 := nextCount cnt64 p12 (largeGap (by decide +kernel))
theorem cnt66 : Nat.count Nat.Prime 331 = 66 := nextCount cnt65 p13 (largeGap (by decide +kernel))
theorem cnt67 : Nat.count Nat.Prime 337 = 67 := nextCount cnt66 p14 (largeGap (by decide +kernel))
theorem cnt68 : Nat.count Nat.Prime 347 = 68 := nextCount cnt67 p15 (largeGap (by decide +kernel))
theorem cnt69 : Nat.count Nat.Prime 349 = 69 := nextCount cnt68 p16 (largeGap (by decide +kernel))
theorem cnt70 : Nat.count Nat.Prime 353 = 70 := nextCount cnt69 p17 (largeGap (by decide +kernel))
theorem cnt71 : Nat.count Nat.Prime 359 = 71 := nextCount cnt70 p18 (largeGap (by decide +kernel))
theorem cnt72 : Nat.count Nat.Prime 367 = 72 := nextCount cnt71 p19 (largeGap (by decide +kernel))
theorem cnt73 : Nat.count Nat.Prime 373 = 73 := nextCount cnt72 p1a (largeGap (by decide +kernel))
theorem cnt74 : Nat.count Nat.Prime 379 = 74 := nextCount cnt73 p1b (largeGap (by decide +kernel))
theorem cnt75 : Nat.count Nat.Prime 383 = 75 := nextCount cnt74 p1c (largeGap (by decide +kernel))
theorem cnt76 : Nat.count Nat.Prime 389 = 76 := nextCount cnt75 p1d (largeGap (by decide +kernel))
theorem cnt77 : Nat.count Nat.Prime 397 = 77 := nextCount cnt76 p1e (largeGap (by decide +kernel))
theorem cnt78 : Nat.count Nat.Prime 401 = 78 := nextCount cnt77 p1f (largeGap (by decide +kernel))
theorem cnt79 : Nat.count Nat.Prime 409 = 79 := nextCount cnt78 p1g (largeGap (by decide +kernel))
theorem cnt80 : Nat.count Nat.Prime 419 = 80 := nextCount cnt79 p1h (largeGap (by decide +kernel))
theorem cnt81 : Nat.count Nat.Prime 421 = 81 := nextCount cnt80 p1i (largeGap (by decide +kernel))
theorem cnt82 : Nat.count Nat.Prime 431 = 82 := nextCount cnt81 p1j (largeGap (by decide +kernel))
theorem cnt83 : Nat.count Nat.Prime 433 = 83 := nextCount cnt82 p1k (largeGap (by decide +kernel))
theorem cnt84 : Nat.count Nat.Prime 439 = 84 := nextCount cnt83 p1l (largeGap (by decide +kernel))
theorem cnt85 : Nat.count Nat.Prime 443 = 85 := nextCount cnt84 p1m (largeGap (by decide +kernel))
theorem cnt86 : Nat.count Nat.Prime 449 = 86 := nextCount cnt85 p1n (largeGap (by decide +kernel))
theorem cnt87 : Nat.count Nat.Prime 457 = 87 := nextCount cnt86 p1o (largeGap (by decide +kernel))
theorem cnt88 : Nat.count Nat.Prime 461 = 88 := nextCount cnt87 p1p (largeGap (by decide +kernel))
theorem cnt89 : Nat.count Nat.Prime 463 = 89 := nextCount cnt88 p1q (largeGap (by decide +kernel))
theorem cnt90 : Nat.count Nat.Prime 467 = 90 := nextCount cnt89 p1r (largeGap (by decide +kernel))
theorem cnt91 : Nat.count Nat.Prime 479 = 91 := nextCount cnt90 p1s (largeGap (by decide +kernel))
theorem cnt92 : Nat.count Nat.Prime 487 = 92 := nextCount cnt91 p1t (largeGap (by decide +kernel))
theorem cnt93 : Nat.count Nat.Prime 491 = 93 := nextCount cnt92 p1u (largeGap (by decide +kernel))
theorem cnt94 : Nat.count Nat.Prime 499 = 94 := nextCount cnt93 p1v (largeGap (by decide +kernel))
theorem cnt95 : Nat.count Nat.Prime 503 = 95 := nextCount cnt94 p1w (largeGap (by decide +kernel))
theorem cnt96 : Nat.count Nat.Prime 509 = 96 := nextCount cnt95 p1x (largeGap (by decide +kernel))
theorem cnt97 : Nat.count Nat.Prime 521 = 97 := nextCount cnt96 p1y (largeGap (by decide +kernel))
theorem cnt98 : Nat.count Nat.Prime 523 = 98 := nextCount cnt97 p1z (largeGap (by decide +kernel))
theorem cnt99 : Nat.count Nat.Prime 541 = 99 := nextCount cnt98 p1A (largeGap (by decide +kernel))
theorem cnt100 : Nat.count Nat.Prime 547 = 100 := nextCount cnt99 p1B (largeGap (by decide +kernel))
theorem cnt101 : Nat.count Nat.Prime 557 = 101 := nextCount cnt100 p1C (largeGap (by decide +kernel))
theorem cnt102 : Nat.count Nat.Prime 563 = 102 := nextCount cnt101 p1D (largeGap (by decide +kernel))
theorem cnt103 : Nat.count Nat.Prime 569 = 103 := nextCount cnt102 p1E (largeGap (by decide +kernel))
theorem cnt104 : Nat.count Nat.Prime 571 = 104 := nextCount cnt103 p1F (largeGap (by decide +kernel))
theorem cnt105 : Nat.count Nat.Prime 577 = 105 := nextCount cnt104 p1G (largeGap (by decide +kernel))
theorem cnt106 : Nat.count Nat.Prime 587 = 106 := nextCount cnt105 p1H (largeGap (by decide +kernel))
theorem cnt107 : Nat.count Nat.Prime 593 = 107 := nextCount cnt106 p1I (largeGap (by decide +kernel))
theorem cnt108 : Nat.count Nat.Prime 599 = 108 := nextCount cnt107 p1J (largeGap (by decide +kernel))
theorem cnt109 : Nat.count Nat.Prime 601 = 109 := nextCount cnt108 p1K (largeGap (by decide +kernel))
theorem cnt110 : Nat.count Nat.Prime 607 = 110 := nextCount cnt109 p1L (largeGap (by decide +kernel))
theorem cnt111 : Nat.count Nat.Prime 613 = 111 := nextCount cnt110 p1M (largeGap (by decide +kernel))
theorem cnt112 : Nat.count Nat.Prime 617 = 112 := nextCount cnt111 p1N (largeGap (by decide +kernel))
theorem cnt113 : Nat.count Nat.Prime 619 = 113 := nextCount cnt112 p1O (largeGap (by decide +kernel))
theorem cnt114 : Nat.count Nat.Prime 631 = 114 := nextCount cnt113 p1P (largeGap (by decide +kernel))
theorem cnt115 : Nat.count Nat.Prime 641 = 115 := nextCount cnt114 p1Q (largeGap (by decide +kernel))
theorem cnt116 : Nat.count Nat.Prime 643 = 116 := nextCount cnt115 p1R (largeGap (by decide +kernel))
theorem cnt117 : Nat.count Nat.Prime 647 = 117 := nextCount cnt116 p1S (largeGap (by decide +kernel))
theorem cnt118 : Nat.count Nat.Prime 653 = 118 := nextCount cnt117 p1T (largeGap (by decide +kernel))
theorem cnt119 : Nat.count Nat.Prime 659 = 119 := nextCount cnt118 p1U (largeGap (by decide +kernel))
theorem cnt120 : Nat.count Nat.Prime 661 = 120 := nextCount cnt119 p1V (largeGap (by decide +kernel))
theorem cnt121 : Nat.count Nat.Prime 673 = 121 := nextCount cnt120 p1W (largeGap (by decide +kernel))
theorem cnt122 : Nat.count Nat.Prime 677 = 122 := nextCount cnt121 p1X (largeGap (by decide +kernel))
theorem cnt123 : Nat.count Nat.Prime 683 = 123 := nextCount cnt122 p1Y (largeGap (by decide +kernel))
theorem cnt124 : Nat.count Nat.Prime 691 = 124 := nextCount cnt123 p1Z (largeGap (by decide +kernel))
theorem cnt125 : Nat.count Nat.Prime 701 = 125 := nextCount cnt124 p20 (largeGap (by decide +kernel))
theorem cnt126 : Nat.count Nat.Prime 709 = 126 := nextCount cnt125 p21 (largeGap (by decide +kernel))
theorem cnt127 : Nat.count Nat.Prime 719 = 127 := nextCount cnt126 p22 (largeGap (by decide +kernel))
theorem cnt128 : Nat.count Nat.Prime 727 = 128 := nextCount cnt127 p23 (largeGap (by decide +kernel))
theorem cnt129 : Nat.count Nat.Prime 733 = 129 := nextCount cnt128 p24 (largeGap (by decide +kernel))
theorem cnt130 : Nat.count Nat.Prime 739 = 130 := nextCount cnt129 p25 (largeGap (by decide +kernel))
theorem cnt131 : Nat.count Nat.Prime 743 = 131 := nextCount cnt130 p26 (largeGap (by decide +kernel))
theorem cnt132 : Nat.count Nat.Prime 751 = 132 := nextCount cnt131 p27 (largeGap (by decide +kernel))
theorem cnt133 : Nat.count Nat.Prime 757 = 133 := nextCount cnt132 p28 (largeGap (by decide +kernel))
theorem cnt134 : Nat.count Nat.Prime 761 = 134 := nextCount cnt133 p29 (largeGap (by decide +kernel))
theorem cnt135 : Nat.count Nat.Prime 769 = 135 := nextCount cnt134 p2a (largeGap (by decide +kernel))
theorem cnt136 : Nat.count Nat.Prime 773 = 136 := nextCount cnt135 p2b (largeGap (by decide +kernel))
theorem cnt137 : Nat.count Nat.Prime 787 = 137 := nextCount cnt136 p2c (largeGap (by decide +kernel))
theorem cnt138 : Nat.count Nat.Prime 797 = 138 := nextCount cnt137 p2d (largeGap (by decide +kernel))
theorem cnt139 : Nat.count Nat.Prime 809 = 139 := nextCount cnt138 p2e (largeGap (by decide +kernel))
theorem cnt140 : Nat.count Nat.Prime 811 = 140 := nextCount cnt139 p2f (largeGap (by decide +kernel))
theorem cnt141 : Nat.count Nat.Prime 821 = 141 := nextCount cnt140 p2g (largeGap (by decide +kernel))
theorem cnt142 : Nat.count Nat.Prime 823 = 142 := nextCount cnt141 p2h (largeGap (by decide +kernel))
theorem cnt143 : Nat.count Nat.Prime 827 = 143 := nextCount cnt142 p2i (largeGap (by decide +kernel))
theorem cnt144 : Nat.count Nat.Prime 829 = 144 := nextCount cnt143 p2j (largeGap (by decide +kernel))
theorem cnt145 : Nat.count Nat.Prime 839 = 145 := nextCount cnt144 p2k (largeGap (by decide +kernel))
theorem cnt146 : Nat.count Nat.Prime 853 = 146 := nextCount cnt145 p2l (largeGap (by decide +kernel))
theorem cnt147 : Nat.count Nat.Prime 857 = 147 := nextCount cnt146 p2m (largeGap (by decide +kernel))
theorem cnt148 : Nat.count Nat.Prime 859 = 148 := nextCount cnt147 p2n (largeGap (by decide +kernel))
theorem cnt149 : Nat.count Nat.Prime 863 = 149 := nextCount cnt148 p2o (largeGap (by decide +kernel))
theorem cnt150 : Nat.count Nat.Prime 877 = 150 := nextCount cnt149 p2p (largeGap (by decide +kernel))
theorem cnt151 : Nat.count Nat.Prime 881 = 151 := nextCount cnt150 p2q (largeGap (by decide +kernel))
theorem cnt152 : Nat.count Nat.Prime 883 = 152 := nextCount cnt151 p2r (largeGap (by decide +kernel))
theorem cnt153 : Nat.count Nat.Prime 887 = 153 := nextCount cnt152 p2s (largeGap (by decide +kernel))
theorem cnt154 : Nat.count Nat.Prime 907 = 154 := nextCount cnt153 p2t (largeGap (by decide +kernel))
theorem cnt155 : Nat.count Nat.Prime 911 = 155 := nextCount cnt154 p2u (largeGap (by decide +kernel))
theorem cnt156 : Nat.count Nat.Prime 919 = 156 := nextCount cnt155 p2v (largeGap (by decide +kernel))
theorem cnt157 : Nat.count Nat.Prime 929 = 157 := nextCount cnt156 p2w (largeGap (by decide +kernel))
theorem cnt158 : Nat.count Nat.Prime 937 = 158 := nextCount cnt157 p2x (largeGap (by decide +kernel))
theorem cnt159 : Nat.count Nat.Prime 941 = 159 := nextCount cnt158 p2y (largeGap (by decide +kernel))
theorem cnt160 : Nat.count Nat.Prime 947 = 160 := nextCount cnt159 p2z (largeGap (by decide +kernel))
theorem cnt161 : Nat.count Nat.Prime 953 = 161 := nextCount cnt160 p2A (largeGap (by decide +kernel))
theorem cnt162 : Nat.count Nat.Prime 967 = 162 := nextCount cnt161 p2B (largeGap (by decide +kernel))
theorem cnt163 : Nat.count Nat.Prime 971 = 163 := nextCount cnt162 p2C (largeGap (by decide +kernel))
theorem cnt164 : Nat.count Nat.Prime 977 = 164 := nextCount cnt163 p2D (largeGap (by decide +kernel))
theorem cnt165 : Nat.count Nat.Prime 983 = 165 := nextCount cnt164 p2E (largeGap (by decide +kernel))
theorem cnt166 : Nat.count Nat.Prime 991 = 166 := nextCount cnt165 p2F (largeGap (by decide +kernel))
theorem cnt167 : Nat.count Nat.Prime 997 = 167 := nextCount cnt166 p2G (largeGap (by decide +kernel))
theorem cnt168 : Nat.count Nat.Prime 1009 = 168 := nextCount cnt167 p2H (largeGap (by decide +kernel))
theorem cnt169 : Nat.count Nat.Prime 1013 = 169 := nextCount cnt168 p2I (largeGap (by decide +kernel))
theorem cnt170 : Nat.count Nat.Prime 1019 = 170 := nextCount cnt169 p2J (largeGap (by decide +kernel))
theorem cnt171 : Nat.count Nat.Prime 1021 = 171 := nextCount cnt170 p2K (largeGap (by decide +kernel))
theorem cnt172 : Nat.count Nat.Prime 1031 = 172 := nextCount cnt171 p2L (largeGap (by decide +kernel))
theorem cnt173 : Nat.count Nat.Prime 1033 = 173 := nextCount cnt172 p2M (largeGap (by decide +kernel))
theorem cnt174 : Nat.count Nat.Prime 1039 = 174 := nextCount cnt173 p2N (largeGap (by decide +kernel))
theorem cnt175 : Nat.count Nat.Prime 1049 = 175 := nextCount cnt174 p2O (largeGap (by decide +kernel))
theorem cnt176 : Nat.count Nat.Prime 1051 = 176 := nextCount cnt175 p2P (largeGap (by decide +kernel))
theorem cnt177 : Nat.count Nat.Prime 1061 = 177 := nextCount cnt176 p2Q (largeGap (by decide +kernel))
theorem cnt178 : Nat.count Nat.Prime 1063 = 178 := nextCount cnt177 p2R (largeGap (by decide +kernel))
theorem cnt179 : Nat.count Nat.Prime 1069 = 179 := nextCount cnt178 p2S (largeGap (by decide +kernel))
theorem cnt180 : Nat.count Nat.Prime 1087 = 180 := nextCount cnt179 p2T (largeGap (by decide +kernel))
theorem cnt181 : Nat.count Nat.Prime 1091 = 181 := nextCount cnt180 p2U (largeGap (by decide +kernel))
theorem cnt182 : Nat.count Nat.Prime 1093 = 182 := nextCount cnt181 p2V (largeGap (by decide +kernel))
theorem cnt183 : Nat.count Nat.Prime 1097 = 183 := nextCount cnt182 p2W (largeGap (by decide +kernel))
theorem cnt184 : Nat.count Nat.Prime 1103 = 184 := nextCount cnt183 p2X (largeGap (by decide +kernel))
theorem cnt185 : Nat.count Nat.Prime 1109 = 185 := nextCount cnt184 p2Y (largeGap (by decide +kernel))
theorem cnt186 : Nat.count Nat.Prime 1117 = 186 := nextCount cnt185 p2Z (largeGap (by decide +kernel))
theorem cnt187 : Nat.count Nat.Prime 1123 = 187 := nextCount cnt186 p30 (largeGap (by decide +kernel))
theorem cnt188 : Nat.count Nat.Prime 1129 = 188 := nextCount cnt187 p31 (largeGap (by decide +kernel))
theorem cnt189 : Nat.count Nat.Prime 1151 = 189 := nextCount cnt188 p32 (largeGap (by decide +kernel))
theorem cnt190 : Nat.count Nat.Prime 1153 = 190 := nextCount cnt189 p33 (largeGap (by decide +kernel))
theorem cnt191 : Nat.count Nat.Prime 1163 = 191 := nextCount cnt190 p34 (largeGap (by decide +kernel))
theorem cnt192 : Nat.count Nat.Prime 1171 = 192 := nextCount cnt191 p35 (largeGap (by decide +kernel))
theorem cnt193 : Nat.count Nat.Prime 1181 = 193 := nextCount cnt192 p36 (largeGap (by decide +kernel))
theorem cnt194 : Nat.count Nat.Prime 1187 = 194 := nextCount cnt193 p37 (largeGap (by decide +kernel))
theorem cnt195 : Nat.count Nat.Prime 1193 = 195 := nextCount cnt194 p38 (largeGap (by decide +kernel))
theorem cnt196 : Nat.count Nat.Prime 1201 = 196 := nextCount cnt195 p39 (largeGap (by decide +kernel))
theorem cnt197 : Nat.count Nat.Prime 1213 = 197 := nextCount cnt196 p3a (largeGap (by decide +kernel))
theorem cnt198 : Nat.count Nat.Prime 1217 = 198 := nextCount cnt197 p3b (largeGap (by decide +kernel))
theorem cnt199 : Nat.count Nat.Prime 1223 = 199 := nextCount cnt198 p3c (largeGap (by decide +kernel))
theorem cnt200 : Nat.count Nat.Prime 1229 = 200 := nextCount cnt199 p3d (largeGap (by decide +kernel))
theorem cnt201 : Nat.count Nat.Prime 1231 = 201 := nextCount cnt200 p3e (largeGap (by decide +kernel))
theorem cnt202 : Nat.count Nat.Prime 1237 = 202 := nextCount cnt201 p3f (largeGap (by decide +kernel))
theorem cnt203 : Nat.count Nat.Prime 1249 = 203 := nextCount cnt202 p3g (largeGap (by decide +kernel))
theorem cnt204 : Nat.count Nat.Prime 1259 = 204 := nextCount cnt203 p3h (largeGap (by decide +kernel))
theorem cnt205 : Nat.count Nat.Prime 1277 = 205 := nextCount cnt204 p3i (largeGap (by decide +kernel))
theorem cnt206 : Nat.count Nat.Prime 1279 = 206 := nextCount cnt205 p3j (largeGap (by decide +kernel))
theorem cnt207 : Nat.count Nat.Prime 1283 = 207 := nextCount cnt206 p3k (largeGap (by decide +kernel))
theorem cnt208 : Nat.count Nat.Prime 1289 = 208 := nextCount cnt207 p3l (largeGap (by decide +kernel))
theorem cnt209 : Nat.count Nat.Prime 1291 = 209 := nextCount cnt208 p3m (largeGap (by decide +kernel))
theorem cnt210 : Nat.count Nat.Prime 1297 = 210 := nextCount cnt209 p3n (largeGap (by decide +kernel))
theorem cnt211 : Nat.count Nat.Prime 1301 = 211 := nextCount cnt210 p3o (largeGap (by decide +kernel))
theorem cnt212 : Nat.count Nat.Prime 1303 = 212 := nextCount cnt211 p3p (largeGap (by decide +kernel))
theorem cnt213 : Nat.count Nat.Prime 1307 = 213 := nextCount cnt212 p3q (largeGap (by decide +kernel))
theorem cnt214 : Nat.count Nat.Prime 1319 = 214 := nextCount cnt213 p3r (largeGap (by decide +kernel))
theorem cnt215 : Nat.count Nat.Prime 1321 = 215 := nextCount cnt214 p3s (largeGap (by decide +kernel))
theorem cnt216 : Nat.count Nat.Prime 1327 = 216 := nextCount cnt215 p3t (largeGap (by decide +kernel))
theorem cnt217 : Nat.count Nat.Prime 1361 = 217 := nextCount cnt216 p3u (largeGap (by decide +kernel))
theorem cnt218 : Nat.count Nat.Prime 1367 = 218 := nextCount cnt217 p3v (largeGap (by decide +kernel))
theorem cnt219 : Nat.count Nat.Prime 1373 = 219 := nextCount cnt218 p3w (largeGap (by decide +kernel))
theorem cnt220 : Nat.count Nat.Prime 1381 = 220 := nextCount cnt219 p3x (largeGap (by decide +kernel))
theorem cnt221 : Nat.count Nat.Prime 1399 = 221 := nextCount cnt220 p3y (largeGap (by decide +kernel))
theorem cnt222 : Nat.count Nat.Prime 1409 = 222 := nextCount cnt221 p3z (largeGap (by decide +kernel))
theorem cnt223 : Nat.count Nat.Prime 1423 = 223 := nextCount cnt222 p3A (largeGap (by decide +kernel))
theorem cnt224 : Nat.count Nat.Prime 1427 = 224 := nextCount cnt223 p3B (largeGap (by decide +kernel))
theorem cnt225 : Nat.count Nat.Prime 1429 = 225 := nextCount cnt224 p3C (largeGap (by decide +kernel))
theorem cnt226 : Nat.count Nat.Prime 1433 = 226 := nextCount cnt225 p3D (largeGap (by decide +kernel))
theorem cnt227 : Nat.count Nat.Prime 1439 = 227 := nextCount cnt226 p3E (largeGap (by decide +kernel))
theorem cnt228 : Nat.count Nat.Prime 1447 = 228 := nextCount cnt227 p3F (largeGap (by decide +kernel))
theorem cnt229 : Nat.count Nat.Prime 1451 = 229 := nextCount cnt228 p3G (largeGap (by decide +kernel))
theorem cnt230 : Nat.count Nat.Prime 1453 = 230 := nextCount cnt229 p3H (largeGap (by decide +kernel))
theorem cnt231 : Nat.count Nat.Prime 1459 = 231 := nextCount cnt230 p3I (largeGap (by decide +kernel))
theorem cnt232 : Nat.count Nat.Prime 1471 = 232 := nextCount cnt231 p3J (largeGap (by decide +kernel))
theorem cnt233 : Nat.count Nat.Prime 1481 = 233 := nextCount cnt232 p3K (largeGap (by decide +kernel))
theorem cnt234 : Nat.count Nat.Prime 1483 = 234 := nextCount cnt233 p3L (largeGap (by decide +kernel))
theorem cnt235 : Nat.count Nat.Prime 1487 = 235 := nextCount cnt234 p3M (largeGap (by decide +kernel))
theorem cnt236 : Nat.count Nat.Prime 1489 = 236 := nextCount cnt235 p3N (largeGap (by decide +kernel))
theorem cnt237 : Nat.count Nat.Prime 1493 = 237 := nextCount cnt236 p3O (largeGap (by decide +kernel))
theorem cnt238 : Nat.count Nat.Prime 1499 = 238 := nextCount cnt237 p3P (largeGap (by decide +kernel))
theorem cnt239 : Nat.count Nat.Prime 1511 = 239 := nextCount cnt238 p3Q (largeGap (by decide +kernel))
theorem cnt240 : Nat.count Nat.Prime 1523 = 240 := nextCount cnt239 p3R (largeGap (by decide +kernel))
theorem cnt241 : Nat.count Nat.Prime 1531 = 241 := nextCount cnt240 p3S (largeGap (by decide +kernel))
theorem cnt242 : Nat.count Nat.Prime 1543 = 242 := nextCount cnt241 p3T (largeGap (by decide +kernel))
theorem cnt243 : Nat.count Nat.Prime 1549 = 243 := nextCount cnt242 p3U (largeGap (by decide +kernel))
theorem cnt244 : Nat.count Nat.Prime 1553 = 244 := nextCount cnt243 p3V (largeGap (by decide +kernel))
theorem cnt245 : Nat.count Nat.Prime 1559 = 245 := nextCount cnt244 p3W (largeGap (by decide +kernel))
theorem cnt246 : Nat.count Nat.Prime 1567 = 246 := nextCount cnt245 p3X (largeGap (by decide +kernel))
theorem cnt247 : Nat.count Nat.Prime 1571 = 247 := nextCount cnt246 p3Y (largeGap (by decide +kernel))
theorem cnt248 : Nat.count Nat.Prime 1579 = 248 := nextCount cnt247 p3Z (largeGap (by decide +kernel))
theorem cnt249 : Nat.count Nat.Prime 1583 = 249 := nextCount cnt248 p40 (largeGap (by decide +kernel))
theorem cnt250 : Nat.count Nat.Prime 1597 = 250 := nextCount cnt249 p41 (largeGap (by decide +kernel))
theorem cnt251 : Nat.count Nat.Prime 1601 = 251 := nextCount cnt250 p42 (largeGap (by decide +kernel))
theorem cnt252 : Nat.count Nat.Prime 1607 = 252 := nextCount cnt251 p43 (largeGap (by decide +kernel))
theorem cnt253 : Nat.count Nat.Prime 1609 = 253 := nextCount cnt252 p44 (largeGap (by decide +kernel))
theorem cnt254 : Nat.count Nat.Prime 1613 = 254 := nextCount cnt253 p45 (largeGap (by decide +kernel))
theorem cnt255 : Nat.count Nat.Prime 1619 = 255 := nextCount cnt254 p46 (largeGap (by decide +kernel))
theorem cnt256 : Nat.count Nat.Prime 1621 = 256 := nextCount cnt255 p47 (largeGap (by decide +kernel))
theorem cnt257 : Nat.count Nat.Prime 1627 = 257 := nextCount cnt256 p48 (largeGap (by decide +kernel))
theorem cnt258 : Nat.count Nat.Prime 1637 = 258 := nextCount cnt257 p49 (largeGap (by decide +kernel))
theorem cnt259 : Nat.count Nat.Prime 1657 = 259 := nextCount cnt258 p4a (largeGap (by decide +kernel))
theorem cnt260 : Nat.count Nat.Prime 1663 = 260 := nextCount cnt259 p4b (largeGap (by decide +kernel))
theorem cnt261 : Nat.count Nat.Prime 1667 = 261 := nextCount cnt260 p4c (largeGap (by decide +kernel))
theorem cnt262 : Nat.count Nat.Prime 1669 = 262 := nextCount cnt261 p4d (largeGap (by decide +kernel))
theorem cnt263 : Nat.count Nat.Prime 1693 = 263 := nextCount cnt262 p4e (largeGap (by decide +kernel))
theorem cnt264 : Nat.count Nat.Prime 1697 = 264 := nextCount cnt263 p4f (largeGap (by decide +kernel))
theorem cnt265 : Nat.count Nat.Prime 1699 = 265 := nextCount cnt264 p4g (largeGap (by decide +kernel))
theorem cnt266 : Nat.count Nat.Prime 1709 = 266 := nextCount cnt265 p4h (largeGap (by decide +kernel))
theorem cnt267 : Nat.count Nat.Prime 1721 = 267 := nextCount cnt266 p4i (largeGap (by decide +kernel))
theorem cnt268 : Nat.count Nat.Prime 1723 = 268 := nextCount cnt267 p4j (largeGap (by decide +kernel))
theorem cnt269 : Nat.count Nat.Prime 1733 = 269 := nextCount cnt268 p4k (largeGap (by decide +kernel))
theorem cnt270 : Nat.count Nat.Prime 1741 = 270 := nextCount cnt269 p4l (largeGap (by decide +kernel))
theorem cnt271 : Nat.count Nat.Prime 1747 = 271 := nextCount cnt270 p4m (largeGap (by decide +kernel))
theorem cnt272 : Nat.count Nat.Prime 1753 = 272 := nextCount cnt271 p4n (largeGap (by decide +kernel))
theorem cnt273 : Nat.count Nat.Prime 1759 = 273 := nextCount cnt272 p4o (largeGap (by decide +kernel))
theorem cnt274 : Nat.count Nat.Prime 1777 = 274 := nextCount cnt273 p4p (largeGap (by decide +kernel))
theorem cnt275 : Nat.count Nat.Prime 1783 = 275 := nextCount cnt274 p4q (largeGap (by decide +kernel))
theorem cnt276 : Nat.count Nat.Prime 1787 = 276 := nextCount cnt275 p4r (largeGap (by decide +kernel))
theorem cnt277 : Nat.count Nat.Prime 1789 = 277 := nextCount cnt276 p4s (largeGap (by decide +kernel))
theorem cnt278 : Nat.count Nat.Prime 1801 = 278 := nextCount cnt277 p4t (largeGap (by decide +kernel))
theorem cnt279 : Nat.count Nat.Prime 1811 = 279 := nextCount cnt278 p4u (largeGap (by decide +kernel))
theorem cnt280 : Nat.count Nat.Prime 1823 = 280 := nextCount cnt279 p4v (largeGap (by decide +kernel))
theorem cnt281 : Nat.count Nat.Prime 1831 = 281 := nextCount cnt280 p4w (largeGap (by decide +kernel))
theorem cnt282 : Nat.count Nat.Prime 1847 = 282 := nextCount cnt281 p4x (largeGap (by decide +kernel))
theorem cnt283 : Nat.count Nat.Prime 1861 = 283 := nextCount cnt282 p4y (largeGap (by decide +kernel))

theorem initial : st 283 0 = (1847,1861) := by
  rw [st,show 283-1=(282:ℕ) by decide,← cnt283,← cnt282,Nat.nth_count p4y,Nat.nth_count p4z]

theorem h0x : st 283 0 = (1847,1861) ∧ ∀ j ≤ 0, b 283 j < 2*10^60 := by
  refine ⟨initial,?_⟩
  intro j hj
  rw [show j=0 by omega,b,initial]
  decide +kernel

theorem h1x : st 283 1 = (1861,3708) ∧ ∀ j ≤ 1, b 283 j < 2*10^60 :=
  stepRecord h0x (fThree 0 0 925) (by decide +kernel)
theorem h2x : st 283 2 = (3708,5569) ∧ ∀ j ≤ 2, b 283 j < 2*10^60 :=
  stepRecord h1x (fOne p9M) (by decide +kernel)
theorem h3x : st 283 3 = (5569,9277) ∧ ∀ j ≤ 3, b 283 j < 2*10^60 :=
  stepRecord h2x (fOne pr0x) (by decide +kernel)
theorem h4x : st 283 4 = (9277,14846) ∧ ∀ j ≤ 4, b 283 j < 2*10^60 :=
  stepRecord h3x (fThree 0 11 569) (by decide +kernel)
theorem h5x : st 283 5 = (14846,24123) ∧ ∀ j ≤ 5, b 283 j < 2*10^60 :=
  stepRecord h4x (fThree 1 9 729) (by decide +kernel)
theorem h6x : st 283 6 = (24123,38969) ∧ ∀ j ≤ 6, b 283 j < 2*10^60 :=
  stepRecord h5x (fThree 5 17 291) (by decide +kernel)
theorem h7x : st 283 7 = (38969,63092) ∧ ∀ j ≤ 7, b 283 j < 2*10^60 :=
  stepRecord h6x (fThree 0 0 15771) (by decide +kernel)
theorem h8x : st 283 8 = (63092,102061) ∧ ∀ j ≤ 8, b 283 j < 2*10^60 :=
  stepRecord h7x (fOne pr1x) (by decide +kernel)
theorem h9x : st 283 9 = (102061,3) ∧ ∀ j ≤ 9, b 283 j < 2*10^60 :=
  stepRecord h8x (fTwo p1 pr2x) (by decide +kernel)
theorem h10x : st 283 10 = (3,102064) ∧ ∀ j ≤ 10, b 283 j < 2*10^60 :=
  stepRecord h9x (fThree 0 0 25514) (by decide +kernel)
theorem h11x : st 283 11 = (102064,102067) ∧ ∀ j ≤ 11, b 283 j < 2*10^60 :=
  stepRecord h10x (fThree 5 5 2081) (by decide +kernel)
theorem h12x : st 283 12 = (102067,29) ∧ ∀ j ≤ 12, b 283 j < 2*10^60 :=
  stepRecord h11x (fTwo p9 pr3x) (by decide +kernel)
theorem h13x : st 283 13 = (29,102096) ∧ ∀ j ≤ 13, b 283 j < 2*10^60 :=
  stepRecord h12x (fThree 0 0 25522) (by decide +kernel)
theorem h14x : st 283 14 = (102096,102125) ∧ ∀ j ≤ 14, b 283 j < 2*10^60 :=
  stepRecord h13x (fThree 3 3 4083) (by decide +kernel)
theorem h15x : st 283 15 = (102125,204221) ∧ ∀ j ≤ 15, b 283 j < 2*10^60 :=
  stepRecord h14x (fThree 15 39 291) (by decide +kernel)
theorem h16x : st 283 16 = (204221,306346) ∧ ∀ j ≤ 16, b 283 j < 2*10^60 :=
  stepRecord h15x (fThree 0 45 3257) (by decide +kernel)
theorem h17x : st 283 17 = (306346,3) ∧ ∀ j ≤ 17, b 283 j < 2*10^60 :=
  stepRecord h16x (fTwo p1 pr4x) (by decide +kernel)
theorem h18x : st 283 18 = (3,306349) ∧ ∀ j ≤ 18, b 283 j < 2*10^60 :=
  stepRecord h17x (fOne pr5x) (by decide +kernel)
theorem h19x : st 283 19 = (306349,306352) ∧ ∀ j ≤ 19, b 283 j < 2*10^60 :=
  stepRecord h18x (fThree 0 0 76586) (by decide +kernel)
theorem h20x : st 283 20 = (306352,631) ∧ ∀ j ≤ 20, b 283 j < 2*10^60 :=
  stepRecord h19x (fTwo p1Q p2D) (by decide +kernel)
theorem h21x : st 283 21 = (631,306983) ∧ ∀ j ≤ 21, b 283 j < 2*10^60 :=
  stepRecord h20x (fThree 17 105 149) (by decide +kernel)
theorem h22x : st 283 22 = (306983,307614) ∧ ∀ j ≤ 22, b 283 j < 2*10^60 :=
  stepRecord h21x (fThree 0 1 51267) (by decide +kernel)
theorem h23x : st 283 23 = (307614,29) ∧ ∀ j ≤ 23, b 283 j < 2*10^60 :=
  stepRecord h22x (fTwo p9 pr6x) (by decide +kernel)
theorem h24x : st 283 24 = (29,307643) ∧ ∀ j ≤ 24, b 283 j < 2*10^60 :=
  stepRecord h23x (fThree 5 69 617) (by decide +kernel)
theorem h25x : st 283 25 = (307643,307672) ∧ ∀ j ≤ 25, b 283 j < 2*10^60 :=
  stepRecord h24x (fThree 0 0 76916) (by decide +kernel)
theorem h26x : st 283 26 = (307672,615315) ∧ ∀ j ≤ 26, b 283 j < 2*10^60 :=
  stepRecord h25x (fThree 1 3 41019) (by decide +kernel)
theorem h27x : st 283 27 = (615315,13) ∧ ∀ j ≤ 27, b 283 j < 2*10^60 :=
  stepRecord h26x (fTwo p5 pr8x) (by decide +kernel)
theorem h28x : st 283 28 = (13,615328) ∧ ∀ j ≤ 28, b 283 j < 2*10^60 :=
  stepRecord h27x (fThree 0 0 153830) (by decide +kernel)
theorem h29x : st 283 29 = (615328,615341) ∧ ∀ j ≤ 29, b 283 j < 2*10^60 :=
  stepRecord h28x (fOne pr10x) (by decide +kernel)
theorem h30x : st 283 30 = (615341,1230669) ∧ ∀ j ≤ 30, b 283 j < 2*10^60 :=
  stepRecord h29x (fThree 1 1 136739) (by decide +kernel)
theorem h31x : st 283 31 = (1230669,1846010) ∧ ∀ j ≤ 31, b 283 j < 2*10^60 :=
  stepRecord h30x (fThree 0 3 184599) (by decide +kernel)
theorem h32x : st 283 32 = (1846010,3076679) ∧ ∀ j ≤ 32, b 283 j < 2*10^60 :=
  stepRecord h31x (fOne pr11x) (by decide +kernel)
theorem h33x : st 283 33 = (3076679,1103) ∧ ∀ j ≤ 33, b 283 j < 2*10^60 :=
  stepRecord h32x (fTwo p2Y p8y) (by decide +kernel)
theorem h34x : st 283 34 = (1103,3077782) ∧ ∀ j ≤ 34, b 283 j < 2*10^60 :=
  stepRecord h33x (fThree 0 15 90521) (by decide +kernel)
theorem h35x : st 283 35 = (3077782,3078885) ∧ ∀ j ≤ 35, b 283 j < 2*10^60 :=
  stepRecord h34x (fThree 1 3 205257) (by decide +kernel)
theorem h36x : st 283 36 = (3078885,6156667) ∧ ∀ j ≤ 36, b 283 j < 2*10^60 :=
  stepRecord h35x (fThree 9 629 885) (by decide +kernel)
theorem h37x : st 283 37 = (6156667,9235552) ∧ ∀ j ≤ 37, b 283 j < 2*10^60 :=
  stepRecord h36x (fThree 0 0 2308886) (by decide +kernel)
theorem h38x : st 283 38 = (9235552,15392219) ∧ ∀ j ≤ 38, b 283 j < 2*10^60 :=
  stepRecord h37x (fOne pr12x) (by decide +kernel)
theorem h39x : st 283 39 = (15392219,24627771) ∧ ∀ j ≤ 39, b 283 j < 2*10^60 :=
  stepRecord h38x (fThree 1 1 2736417) (by decide +kernel)
theorem h40x : st 283 40 = (24627771,40019990) ∧ ∀ j ≤ 40, b 283 j < 2*10^60 :=
  stepRecord h39x (fThree 0 3 4001997) (by decide +kernel)
theorem h41x : st 283 41 = (40019990,64647761) ∧ ∀ j ≤ 41, b 283 j < 2*10^60 :=
  stepRecord h40x (fOne pr14x) (by decide +kernel)
theorem h42x : st 283 42 = (64647761,104667751) ∧ ∀ j ≤ 42, b 283 j < 2*10^60 :=
  stepRecord h41x (fThree 17 165 32985) (by decide +kernel)
theorem h43x : st 283 43 = (104667751,169315512) ∧ ∀ j ≤ 43, b 283 j < 2*10^60 :=
  stepRecord h42x (fThree 0 0 42328876) (by decide +kernel)
theorem h44x : st 283 44 = (169315512,383) ∧ ∀ j ≤ 44, b 283 j < 2*10^60 :=
  stepRecord h43x (fTwo p1d pr15x) (by decide +kernel)
theorem h45x : st 283 45 = (383,169315895) ∧ ∀ j ≤ 45, b 283 j < 2*10^60 :=
  stepRecord h44x (fThree 3 5 4837595) (by decide +kernel)
theorem h46x : st 283 46 = (169315895,169316278) ∧ ∀ j ≤ 46, b 283 j < 2*10^60 :=
  stepRecord h45x (fThree 0 45 1801235) (by decide +kernel)
theorem h47x : st 283 47 = (169316278,338632173) ∧ ∀ j ≤ 47, b 283 j < 2*10^60 :=
  stepRecord h46x (fThree 1 1 37625795) (by decide +kernel)
theorem h48x : st 283 48 = (338632173,19) ∧ ∀ j ≤ 48, b 283 j < 2*10^60 :=
  stepRecord h47x (fTwo p7 pr17x) (by decide +kernel)
theorem h49x : st 283 49 = (19,338632192) ∧ ∀ j ≤ 49, b 283 j < 2*10^60 :=
  stepRecord h48x (fThree 0 0 84658046) (by decide +kernel)
theorem h50x : st 283 50 = (338632192,338632211) ∧ ∀ j ≤ 50, b 283 j < 2*10^60 :=
  stepRecord h49x (fThree 51 57 108291) (by decide +kernel)
theorem h51x : st 283 51 = (338632211,677264403) ∧ ∀ j ≤ 51, b 283 j < 2*10^60 :=
  stepRecord h50x (fThree 1 455 493991) (by decide +kernel)
theorem h52x : st 283 52 = (677264403,1015896614) ∧ ∀ j ≤ 52, b 283 j < 2*10^60 :=
  stepRecord h51x (fThree 0 21 22084707) (by decide +kernel)
theorem h53x : st 283 53 = (1015896614,1693161017) ∧ ∀ j ≤ 53, b 283 j < 2*10^60 :=
  stepRecord h52x (fOne pr20x) (by decide +kernel)
theorem h54x : st 283 54 = (1693161017,7) ∧ ∀ j ≤ 54, b 283 j < 2*10^60 :=
  stepRecord h53x (fTwo p3 pr22x) (by decide +kernel)
theorem h55x : st 283 55 = (7,1693161024) ∧ ∀ j ≤ 55, b 283 j < 2*10^60 :=
  stepRecord h54x (fThree 0 0 423290254) (by decide +kernel)
theorem h56x : st 283 56 = (1693161024,1693161031) ∧ ∀ j ≤ 56, b 283 j < 2*10^60 :=
  stepRecord h55x (fThree 21 741 99077) (by decide +kernel)
theorem h57x : st 283 57 = (1693161031,3386322055) ∧ ∀ j ≤ 57, b 283 j < 2*10^60 :=
  stepRecord h56x (fThree 3 15 39839081) (by decide +kernel)
theorem h58x : st 283 58 = (3386322055,5079483086) ∧ ∀ j ≤ 58, b 283 j < 2*10^60 :=
  stepRecord h57x (fThree 0 23267 109145) (by decide +kernel)
theorem h59x : st 283 59 = (5079483086,8465805141) ∧ ∀ j ≤ 59, b 283 j < 2*10^60 :=
  stepRecord h58x (fThree 1 125 22219959) (by decide +kernel)
theorem h60x : st 283 60 = (8465805141,13545288227) ∧ ∀ j ≤ 60, b 283 j < 2*10^60 :=
  stepRecord h59x (fThree 35 65 5464011) (by decide +kernel)
theorem h61x : st 283 61 = (13545288227,22011093368) ∧ ∀ j ≤ 61, b 283 j < 2*10^60 :=
  stepRecord h60x (fThree 0 0 5502773340) (by decide +kernel)
theorem h62x : st 283 62 = (22011093368,35556381595) ∧ ∀ j ≤ 62, b 283 j < 2*10^60 :=
  stepRecord h61x (fThree 3 5 1015896615) (by decide +kernel)
theorem h63x : st 283 63 = (35556381595,57567474963) ∧ ∀ j ≤ 63, b 283 j < 2*10^60 :=
  stepRecord h62x (fThree 1 1 6396386105) (by decide +kernel)
theorem h64x : st 283 64 = (57567474963,93123856558) ∧ ∀ j ≤ 64, b 283 j < 2*10^60 :=
  stepRecord h63x (fThree 0 88787 524409) (by decide +kernel)
theorem h65x : st 283 65 = (93123856558,150691331521) ∧ ∀ j ≤ 65, b 283 j < 2*10^60 :=
  stepRecord h64x (fThree 45 227 14000865) (by decide +kernel)
theorem h66x : st 283 66 = (150691331521,243815188079) ∧ ∀ j ≤ 66, b 283 j < 2*10^60 :=
  stepRecord h65x (fThree 15 41 333536507) (by decide +kernel)
theorem h67x : st 283 67 = (243815188079,394506519600) ∧ ∀ j ≤ 67, b 283 j < 2*10^60 :=
  stepRecord h66x (fThree 0 0 98626629898) (by decide +kernel)
theorem h68x : st 283 68 = (394506519600,638321707679) ∧ ∀ j ≤ 68, b 283 j < 2*10^60 :=
  stepRecord h67x (fOne pr27x) (by decide +kernel)
theorem h69x : st 283 69 = (638321707679,1032828227279) ∧ ∀ j ≤ 69, b 283 j < 2*10^60 :=
  stepRecord h68x (fThree 51 419 46288181) (by decide +kernel)
theorem h70x : st 283 70 = (1032828227279,1671149934958) ∧ ∀ j ≤ 70, b 283 j < 2*10^60 :=
  stepRecord h69x (fThree 0 5 119367852495) (by decide +kernel)
theorem h71x : st 283 71 = (1671149934958,2703978162237) ∧ ∀ j ≤ 71, b 283 j < 2*10^60 :=
  stepRecord h70x (fThree 1 9 81938732187) (by decide +kernel)
theorem h72x : st 283 72 = (2703978162237,4375128097195) ∧ ∀ j ≤ 72, b 283 j < 2*10^60 :=
  stepRecord h71x (fThree 3 39 21342088277) (by decide +kernel)
theorem h73x : st 283 73 = (4375128097195,7079106259432) ∧ ∀ j ≤ 73, b 283 j < 2*10^60 :=
  stepRecord h72x (fThree 0 0 1769776564856) (by decide +kernel)
theorem h74x : st 283 74 = (7079106259432,11454234356627) ∧ ∀ j ≤ 74, b 283 j < 2*10^60 :=
  stepRecord h73x (fOne pr29x) (by decide +kernel)
theorem h75x : st 283 75 = (11454234356627,18533340616059) ∧ ∀ j ≤ 75, b 283 j < 2*10^60 :=
  stepRecord h74x (fThree 1 1 2059260068449) (by decide +kernel)
theorem h76x : st 283 76 = (18533340616059,29987574972686) ∧ ∀ j ≤ 76, b 283 j < 2*10^60 :=
  stepRecord h75x (fThree 0 23207 646033325) (by decide +kernel)
theorem h77x : st 283 77 = (29987574972686,48520915588745) ∧ ∀ j ≤ 77, b 283 j < 2*10^60 :=
  stepRecord h76x (fThree 3 351 27490603731) (by decide +kernel)
theorem h78x : st 283 78 = (48520915588745,7) ∧ ∀ j ≤ 78, b 283 j < 2*10^60 :=
  stepRecord h77x (fTwo p3 pr32x) (by decide +kernel)
theorem h79x : st 283 79 = (7,48520915588752) ∧ ∀ j ≤ 79, b 283 j < 2*10^60 :=
  stepRecord h78x (fThree 0 0 12130228897186) (by decide +kernel)
theorem h80x : st 283 80 = (48520915588752,79) ∧ ∀ j ≤ 80, b 283 j < 2*10^60 :=
  stepRecord h79x (fTwo pl pr34x) (by decide +kernel)
theorem h81x : st 283 81 = (79,48520915588831) ∧ ∀ j ≤ 81, b 283 j < 2*10^60 :=
  stepRecord h80x (fThree 5 5 990222767117) (by decide +kernel)
theorem h82x : st 283 82 = (48520915588831,48520915588910) ∧ ∀ j ≤ 82, b 283 j < 2*10^60 :=
  stepRecord h81x (fThree 0 3 4852091558889) (by decide +kernel)
theorem h83x : st 283 83 = (48520915588910,97041831177741) ∧ ∀ j ≤ 83, b 283 j < 2*10^60 :=
  stepRecord h82x (fThree 1 35 874250731329) (by decide +kernel)
theorem h84x : st 283 84 = (97041831177741,145562746766651) ∧ ∀ j ≤ 84, b 283 j < 2*10^60 :=
  stepRecord h83x (fThree 27 95 51746443925) (by decide +kernel)
theorem h85x : st 283 85 = (145562746766651,242604577944392) ∧ ∀ j ≤ 85, b 283 j < 2*10^60 :=
  stepRecord h84x (fThree 0 0 60651144486096) (by decide +kernel)
theorem h86x : st 283 86 = (242604577944392,388167324711043) ∧ ∀ j ≤ 86, b 283 j < 2*10^60 :=
  stepRecord h85x (fThree 189 6341 320398809) (by decide +kernel)
theorem h87x : st 283 87 = (388167324711043,630771902655435) ∧ ∀ j ≤ 87, b 283 j < 2*10^60 :=
  stepRecord h86x (fThree 1 1 70085766961713) (by decide +kernel)
theorem h88x : st 283 88 = (630771902655435,1018939227366478) ∧ ∀ j ≤ 88, b 283 j < 2*10^60 :=
  stepRecord h87x (fThree 0 9 46315419425747) (by decide +kernel)
theorem h89x : st 283 89 = (1018939227366478,1649711130021913) ∧ ∀ j ≤ 89, b 283 j < 2*10^60 :=
  stepRecord h88x (fThree 5 29 7602355437887) (by decide +kernel)
theorem h90x : st 283 90 = (1649711130021913,3233983) ∧ ∀ j ≤ 90, b 283 j < 2*10^60 :=
  stepRecord h89x (fTwo pr35x pr38x) (by decide +kernel)
theorem h91x : st 283 91 = (3233983,1649711133255896) ∧ ∀ j ≤ 91, b 283 j < 2*10^60 :=
  stepRecord h90x (fThree 0 0 412427783313972) (by decide +kernel)
theorem h92x : st 283 92 = (1649711133255896,1649711136489879) ∧ ∀ j ≤ 92, b 283 j < 2*10^60 :=
  stepRecord h91x (fThree 1 4251 129297839679) (by decide +kernel)
theorem h93x : st 283 93 = (1649711136489879,3299422269745775) ∧ ∀ j ≤ 93, b 283 j < 2*10^60 :=
  stepRecord h92x (fThree 3 3 131976890789829) (by decide +kernel)
theorem h94x : st 283 94 = (3299422269745775,2) ∧ ∀ j ≤ 94, b 283 j < 2*10^60 :=
  stepRecord h93x (fTwo p0 pr41x) (by decide +kernel)
theorem h95x : st 283 95 = (2,3299422269745777) ∧ ∀ j ≤ 95, b 283 j < 2*10^60 :=
  stepRecord h94x (fThree 5 135 3440482033101) (by decide +kernel)
theorem h96x : st 283 96 = (3299422269745777,3299422269745779) ∧ ∀ j ≤ 96, b 283 j < 2*10^60 :=
  stepRecord h95x (fThree 1 112059 9814363811) (by decide +kernel)
theorem h97x : st 283 97 = (3299422269745779,6598844539491556) ∧ ∀ j ≤ 97, b 283 j < 2*10^60 :=
  stepRecord h96x (fThree 0 0 1649711134872887) (by decide +kernel)
theorem h98x : st 283 98 = (6598844539491556,9898266809237335) ∧ ∀ j ≤ 98, b 283 j < 2*10^60 :=
  stepRecord h97x (fThree 3 27 68263909029221) (by decide +kernel)
theorem h99x : st 283 99 = (9898266809237335,16497111348728891) ∧ ∀ j ≤ 99, b 283 j < 2*10^60 :=
  stepRecord h98x (fThree 29 4355 122140207071) (by decide +kernel)
theorem h100x : st 283 100 = (16497111348728891,26395378157966226) ∧ ∀ j ≤ 100, b 283 j < 2*10^60 :=
  stepRecord h99x (fThree 0 1 4399229692994369) (by decide +kernel)
theorem h101x : st 283 101 = (26395378157966226,23) ∧ ∀ j ≤ 101, b 283 j < 2*10^60 :=
  stepRecord h100x (fTwo p8 pr46x) (by decide +kernel)
theorem h102x : st 283 102 = (23,26395378157966249) ∧ ∀ j ≤ 102, b 283 j < 2*10^60 :=
  stepRecord h101x (fThree 59 65 6458374885725) (by decide +kernel)
theorem h103x : st 283 103 = (26395378157966249,26395378157966272) ∧ ∀ j ≤ 103, b 283 j < 2*10^60 :=
  stepRecord h102x (fThree 0 0 6598844539491566) (by decide +kernel)
theorem h104x : st 283 104 = (26395378157966272,52790756315932521) ∧ ∀ j ≤ 104, b 283 j < 2*10^60 :=
  stepRecord h103x (fThree 1 1 5865639590659167) (by decide +kernel)
theorem h105x : st 283 105 = (52790756315932521,79186134473898793) ∧ ∀ j ≤ 105, b 283 j < 2*10^60 :=
  stepRecord h104x (fThree 9 107 66043481629605) (by decide +kernel)
theorem h106x : st 283 106 = (79186134473898793,131976890789831314) ∧ ∀ j ≤ 106, b 283 j < 2*10^60 :=
  stepRecord h105x (fThree 0 29 2128659528868245) (by decide +kernel)
theorem h107x : st 283 107 = (131976890789831314,211163025263730107) ∧ ∀ j ≤ 107, b 283 j < 2*10^60 :=
  stepRecord h106x (fThree 197 275 3830760758007) (by decide +kernel)
theorem h108x : st 283 108 = (211163025263730107,343139916053561421) ∧ ∀ j ≤ 108, b 283 j < 2*10^60 :=
  stepRecord h107x (fThree 1 129 873129557388195) (by decide +kernel)
theorem h109x : st 283 109 = (343139916053561421,554302941317291528) ∧ ∀ j ≤ 109, b 283 j < 2*10^60 :=
  stepRecord h108x (fThree 0 0 138575735329322880) (by decide +kernel)
theorem h110x : st 283 110 = (554302941317291528,13) ∧ ∀ j ≤ 110, b 283 j < 2*10^60 :=
  stepRecord h109x (fTwo p5 pr50x) (by decide +kernel)
theorem h111x : st 283 111 = (13,554302941317291541) ∧ ∀ j ≤ 111, b 283 j < 2*10^60 :=
  stepRecord h110x (fThree 1 2606885 70876738079) (by decide +kernel)
theorem h112x : st 283 112 = (554302941317291541,554302941317291554) ∧ ∀ j ≤ 112, b 283 j < 2*10^60 :=
  stepRecord h111x (fThree 0 1055807 262501523151) (by decide +kernel)
theorem h113x : st 283 113 = (554302941317291554,1108605882634583095) ∧ ∀ j ≤ 113, b 283 j < 2*10^60 :=
  stepRecord h112x (fThree 3 5 31674453789559515) (by decide +kernel)
theorem h114x : st 283 114 = (1108605882634583095,1662908823951874649) ∧ ∀ j ≤ 114, b 283 j < 2*10^60 :=
  stepRecord h113x (fThree 195 2369 3560169355925) (by decide +kernel)
theorem h115x : st 283 115 = (1662908823951874649,2771514706586457744) ∧ ∀ j ≤ 115, b 283 j < 2*10^60 :=
  stepRecord h114x (fThree 0 0 692878676646614434) (by decide +kernel)
theorem h116x : st 283 116 = (2771514706586457744,4434423530538332393) ∧ ∀ j ≤ 116, b 283 j < 2*10^60 :=
  stepRecord h115x (fThree 45 19741667 4779202649) (by decide +kernel)
theorem h117x : st 283 117 = (4434423530538332393,7205938237124790137) ∧ ∀ j ≤ 117, b 283 j < 2*10^60 :=
  stepRecord h116x (fThree 11 10301 53800149598881) (by decide +kernel)
theorem h118x : st 283 118 = (7205938237124790137,11640361767663122530) ∧ ∀ j ≤ 118, b 283 j < 2*10^60 :=
  stepRecord h117x (fThree 0 3 1164036176766312251) (by decide +kernel)
theorem h119x : st 283 119 = (11640361767663122530,18846300004787912667) ∧ ∀ j ≤ 119, b 283 j < 2*10^60 :=
  stepRecord h118x (fThree 1 617 10148788370914329) (by decide +kernel)
theorem h120x : st 283 120 = (18846300004787912667,2553039943) ∧ ∀ j ≤ 120, b 283 j < 2*10^60 :=
  stepRecord h119x (fTwo pr53x pr55x) (by decide +kernel)
theorem h121x : st 283 121 = (2553039943,18846300007340952610) ∧ ∀ j ≤ 121, b 283 j < 2*10^60 :=
  stepRecord h120x (fThree 0 3 1884630000734095259) (by decide +kernel)
theorem h122x : st 283 122 = (18846300007340952610,18846300009893992553) ∧ ∀ j ≤ 122, b 283 j < 2*10^60 :=
  stepRecord h121x (fThree 69 329 801936088247051) (by decide +kernel)
theorem h123x : st 283 123 = (18846300009893992553,37692600017234945163) ∧ ∀ j ≤ 123, b 283 j < 2*10^60 :=
  stepRecord h122x (fThree 1 87 141170786581404287) (by decide +kernel)
theorem h124x : st 283 124 = (37692600017234945163,56538900027128937716) ∧ ∀ j ≤ 124, b 283 j < 2*10^60 :=
  stepRecord h123x (fThree 0 0 14134725006782234427) (by decide +kernel)
theorem h125x : st 283 125 = (56538900027128937716,94231500044363882879) ∧ ∀ j ≤ 125, b 283 j < 2*10^60 :=
  stepRecord h124x (fThree 5 209 63799255277159025) (by decide +kernel)
theorem h126x : st 283 126 = (94231500044363882879,150770400071492820595) ∧ ∀ j ≤ 126, b 283 j < 2*10^60 :=
  stepRecord h125x (fThree 3 51347 587237921172729) (by decide +kernel)
theorem h127x : st 283 127 = (150770400071492820595,245001900115856703474) ∧ ∀ j ≤ 127, b 283 j < 2*10^60 :=
  stepRecord h126x (fThree 0 1 40833650019309450577) (by decide +kernel)
theorem h128x : st 283 128 = (245001900115856703474,9907) ∧ ∀ j ≤ 128, b 283 j < 2*10^60 :=
  stepRecord h127x (fTwo pr56x pr60x) (by decide +kernel)
theorem h129x : st 283 129 = (9907,245001900115856713381) ∧ ∀ j ≤ 129, b 283 j < 2*10^60 :=
  stepRecord h128x (fThree 5280167 81525 569141385) (by decide +kernel)
theorem h130x : st 283 130 = (245001900115856713381,245001900115856723288) ∧ ∀ j ≤ 130, b 283 j < 2*10^60 :=
  stepRecord h129x (fThree 0 0 61250475028964180820) (by decide +kernel)
theorem h131x : st 283 131 = (245001900115856723288,490003800231713436669) ∧ ∀ j ≤ 131, b 283 j < 2*10^60 :=
  stepRecord h130x (fThree 1 5 23333514296748258887) (by decide +kernel)
theorem h132x : st 283 132 = (490003800231713436669,735005700347570159957) ∧ ∀ j ≤ 132, b 283 j < 2*10^60 :=
  stepRecord h131x (fOne pr64x) (by decide +kernel)
theorem h133x : st 283 133 = (735005700347570159957,1225009500579283596626) ∧ ∀ j ≤ 133, b 283 j < 2*10^60 :=
  stepRecord h132x (fThree 0 1051998557 582229647605) (by decide +kernel)
theorem h134x : st 283 134 = (1225009500579283596626,1960015200926853756583) ∧ ∀ j ≤ 134, b 283 j < 2*10^60 :=
  stepRecord h133x (fThree 39 1977 24156265185999995) (by decide +kernel)
theorem h135x : st 283 135 = (1960015200926853756583,3185024701506137353209) ∧ ∀ j ≤ 135, b 283 j < 2*10^60 :=
  stepRecord h134x (fThree 1 29 34247577435549864011) (by decide +kernel)
theorem h136x : st 283 136 = (3185024701506137353209,5145039902432991109792) ∧ ∀ j ≤ 136, b 283 j < 2*10^60 :=
  stepRecord h135x (fThree 0 0 1286259975608247777446) (by decide +kernel)
theorem h137x : st 283 137 = (5145039902432991109792,8330064603939128463001) ∧ ∀ j ≤ 137, b 283 j < 2*10^60 :=
  stepRecord h136x (fThree 275 4593311 6547003305299) (by decide +kernel)
theorem h138x : st 283 138 = (8330064603939128463001,13475104506372119572793) ∧ ∀ j ≤ 138, b 283 j < 2*10^60 :=
  stepRecord h137x (fThree 11 21 45067239151746219305) (by decide +kernel)
theorem h139x : st 283 139 = (13475104506372119572793,21805169110311248035794) ∧ ∀ j ≤ 139, b 283 j < 2*10^60 :=
  stepRecord h138x (fThree 0 1 3634194851718541339297) (by decide +kernel)
theorem h140x : st 283 140 = (21805169110311248035794,35280273616683367608587) ∧ ∀ j ≤ 140, b 283 j < 2*10^60 :=
  stepRecord h139x (fOne pr69x) (by decide +kernel)
theorem h141x : st 283 141 = (35280273616683367608587,57085442726994615644381) ∧ ∀ j ≤ 141, b 283 j < 2*10^60 :=
  stepRecord h140x (fThree 9 4671 1110546908293185525) (by decide +kernel)
theorem h142x : st 283 142 = (57085442726994615644381,92365716343677983252968) ∧ ∀ j ≤ 142, b 283 j < 2*10^60 :=
  stepRecord h141x (fThree 0 0 23091429085919495813240) (by decide +kernel)
theorem h143x : st 283 143 = (92365716343677983252968,149451159070672598897349) ∧ ∀ j ≤ 143, b 283 j < 2*10^60 :=
  stepRecord h142x (fThree 1 51 939944396670896848409) (by decide +kernel)
theorem h144x : st 283 144 = (149451159070672598897349,241816875414350582150317) ∧ ∀ j ≤ 144, b 283 j < 2*10^60 :=
  stepRecord h143x (fOne pr72x) (by decide +kernel)
theorem h145x : st 283 145 = (241816875414350582150317,391268034485023181047666) ∧ ∀ j ≤ 145, b 283 j < 2*10^60 :=
  stepRecord h144x (fThree 0 11 15048770557116276194139) (by decide +kernel)
theorem h146x : st 283 146 = (391268034485023181047666,562459) ∧ ∀ j ≤ 146, b 283 j < 2*10^60 :=
  stepRecord h145x (fTwo pr74x pr81x) (by decide +kernel)
theorem h147x : st 283 147 = (562459,391268034485023181610125) ∧ ∀ j ≤ 147, b 283 j < 2*10^60 :=
  stepRecord h146x (fThree 3 3 15650721379400927264403) (by decide +kernel)
theorem h148x : st 283 148 = (391268034485023181610125,391268034485023182172584) ∧ ∀ j ≤ 148, b 283 j < 2*10^60 :=
  stepRecord h147x (fThree 0 0 97817008621255795543144) (by decide +kernel)
theorem h149x : st 283 149 = (391268034485023182172584,782536068970046363782709) ∧ ∀ j ≤ 149, b 283 j < 2*10^60 :=
  stepRecord h148x (fThree 51 107 135457169633035548515) (by decide +kernel)
theorem h150x : st 283 150 = (782536068970046363782709,1173804103455069545955293) ∧ ∀ j ≤ 150, b 283 j < 2*10^60 :=
  stepRecord h149x (fThree 5 5 23955185784797337672555) (by decide +kernel)
theorem h151x : st 283 151 = (1173804103455069545955293,1956340172425115909738002) ∧ ∀ j ≤ 151, b 283 j < 2*10^60 :=
  stepRecord h150x (fThree 0 101651 9622638645318465315) (by decide +kernel)
theorem h152x : st 283 152 = (1956340172425115909738002,3130144275880185455693295) ∧ ∀ j ≤ 152, b 283 j < 2*10^60 :=
  stepRecord h151x (fThree 1 1 347793808431131717299253) (by decide +kernel)
theorem h153x : st 283 153 = (3130144275880185455693295,5086484448305301365431297) ∧ ∀ j ≤ 153, b 283 j < 2*10^60 :=
  stepRecord h152x (fThree 17 137 1925969120903181130415) (by decide +kernel)
theorem h154x : st 283 154 = (5086484448305301365431297,8216628724185486821124592) ∧ ∀ j ≤ 154, b 283 j < 2*10^60 :=
  stepRecord h153x (fThree 0 0 2054157181046371705281146) (by decide +kernel)
theorem h155x : st 283 155 = (8216628724185486821124592,5849) ∧ ∀ j ≤ 155, b 283 j < 2*10^60 :=
  stepRecord h154x (fTwo pa2 pr87x) (by decide +kernel)
theorem h156x : st 283 156 = (5849,8216628724185486821130441) ∧ ∀ j ≤ 156, b 283 j < 2*10^60 :=
  stepRecord h155x (fThree 1 155 17445071601243071807069) (by decide +kernel)
theorem h157x : st 283 157 = (8216628724185486821130441,8216628724185486821136290) ∧ ∀ j ≤ 157, b 283 j < 2*10^60 :=
  stepRecord h156x (fThree 0 3 821662872418548682113627) (by decide +kernel)
theorem h158x : st 283 158 = (8216628724185486821136290,16433257448370973642266731) ∧ ∀ j ≤ 158, b 283 j < 2*10^60 :=
  stepRecord h157x (fThree 11 11 97238209753674400250097) (by decide +kernel)
theorem h159x : st 283 159 = (16433257448370973642266731,24649886172556460463403021) ∧ ∀ j ≤ 159, b 283 j < 2*10^60 :=
  stepRecord h158x (fThree 5 885 3970025152610156299467) (by decide +kernel)
theorem h160x : st 283 160 = (24649886172556460463403021,41083143620927434105669752) ∧ ∀ j ≤ 160, b 283 j < 2*10^60 :=
  stepRecord h159x (fThree 0 0 10270785905231858526417436) (by decide +kernel)
theorem h161x : st 283 161 = (41083143620927434105669752,65733029793483894569072773) ∧ ∀ j ≤ 161, b 283 j < 2*10^60 :=
  stepRecord h160x (fThree 281 1149 201800338907890494879) (by decide +kernel)
theorem h162x : st 283 162 = (65733029793483894569072773,106816173414411328674742525) ∧ ∀ j ≤ 162, b 283 j < 2*10^60 :=
  stepRecord h161x (fThree 3 3 4272646936576453146989699) (by decide +kernel)
theorem h163x : st 283 163 = (106816173414411328674742525,172549203207895223243815298) ∧ ∀ j ≤ 163, b 283 j < 2*10^60 :=
  stepRecord h162x (fThree 0 1479 58254288726500750588727) (by decide +kernel)
theorem h164x : st 283 164 = (172549203207895223243815298,279365376622306551918557823) ∧ ∀ j ≤ 164, b 283 j < 2*10^60 :=
  stepRecord h163x (fThree 1 1 31040597402478505768728645) (by decide +kernel)
theorem h165x : st 283 165 = (279365376622306551918557823,451914579830201775162373121) ∧ ∀ j ≤ 165, b 283 j < 2*10^60 :=
  stepRecord h164x (fThree 11 71 476200821738884905334427) (by decide +kernel)
theorem h166x : st 283 166 = (451914579830201775162373121,731279956452508327080930944) ∧ ∀ j ≤ 166, b 283 j < 2*10^60 :=
  stepRecord h165x (fThree 0 0 182819989113127081770232734) (by decide +kernel)
theorem h167x : st 283 167 = (731279956452508327080930944,1183194536282710102243304065) ∧ ∀ j ≤ 167, b 283 j < 2*10^60 :=
  stepRecord h166x (fThree 3 5 33805558179506002921237257) (by decide +kernel)
theorem h168x : st 283 168 = (1183194536282710102243304065,1914474492735218429324235009) ∧ ∀ j ≤ 168, b 283 j < 2*10^60 :=
  stepRecord h167x (fThree 1 459 1384291028731177461550421) (by decide +kernel)
theorem h169x : st 283 169 = (1914474492735218429324235009,2) ∧ ∀ j ≤ 169, b 283 j < 2*10^60 :=
  stepRecord h168x (fTwo p0 pr91x) (by decide +kernel)
theorem h170x : st 283 170 = (2,1914474492735218429324235011) ∧ ∀ j ≤ 170, b 283 j < 2*10^60 :=
  stepRecord h169x (fThree 1541 5859 211695651433099515455) (by decide +kernel)
theorem h171x : st 283 171 = (1914474492735218429324235011,73094335981) ∧ ∀ j ≤ 171, b 283 j < 2*10^60 :=
  stepRecord h170x (fTwo pr94x pr98x) (by decide +kernel)
theorem h172x : st 283 172 = (73094335981,1914474492735218502418570992) ∧ ∀ j ≤ 172, b 283 j < 2*10^60 :=
  stepRecord h171x (fThree 0 0 478618623183804625604642746) (by decide +kernel)
theorem h173x : st 283 173 = (1914474492735218502418570992,1914474492735218575512906973) ∧ ∀ j ≤ 173, b 283 j < 2*10^60 :=
  stepRecord h172x (cofactor 9 174043135703201688682991541 (witness (by decide +kernel))) (by decide +kernel)
theorem h174x : st 283 174 = (1914474492735218575512906973,3828948985470437077931477965) ∧ ∀ j ≤ 174, b 283 j < 2*10^60 :=
  stepRecord h173x (fThree 3 11 58906907468775955045099659) (by decide +kernel)
theorem h175x : st 283 175 = (3828948985470437077931477965,5743423478205655653444384938) ∧ ∀ j ≤ 175, b 283 j < 2*10^60 :=
  stepRecord h174x (fThree 0 2661 1078374667331140753556961) (by decide +kernel)
theorem h176x : st 283 176 = (5743423478205655653444384938,9572372463676092731375862903) ∧ ∀ j ≤ 176, b 283 j < 2*10^60 :=
  stepRecord h175x (fThree 1 5 455827260175052034827422041) (by decide +kernel)
theorem h177x : st 283 177 = (9572372463676092731375862903,15315795941881748384820247841) ∧ ∀ j ≤ 177, b 283 j < 2*10^60 :=
  stepRecord h176x (fThree 15 8837 101926594982675365092005) (by decide +kernel)
theorem h178x : st 283 178 = (15315795941881748384820247841,24888168405557841116196110744) ∧ ∀ j ≤ 178, b 283 j < 2*10^60 :=
  stepRecord h177x (fThree 0 0 6222042101389460279049027684) (by decide +kernel)
theorem h179x : st 283 179 = (24888168405557841116196110744,40203964347439589501016358585) ∧ ∀ j ≤ 179, b 283 j < 2*10^60 :=
  stepRecord h178x (fThree 3 7341347 1095274570039909272831) (by decide +kernel)
theorem h180x : st 283 180 = (40203964347439589501016358585,65092132752997430617212469329) ∧ ∀ j ≤ 180, b 283 j < 2*10^60 :=
  stepRecord h179x (fThree 1 1 7232459194777492290801385479) (by decide +kernel)
theorem h181x : st 283 181 = (65092132752997430617212469329,105296097100437020118228827914) ∧ ∀ j ≤ 181, b 283 j < 2*10^60 :=
  stepRecord h180x (fThree 0 11 4049849888478346927624185687) (by decide +kernel)
theorem h182x : st 283 182 = (105296097100437020118228827914,170388229853434450735441297243) ∧ ∀ j ≤ 182, b 283 j < 2*10^60 :=
  stepRecord h181x (fThree 981 16221 10684517262765820071425) (by decide +kernel)
theorem h183x : st 283 183 = (170388229853434450735441297243,275684326953871470853670125157) ∧ ∀ j ≤ 183, b 283 j < 2*10^60 :=
  stepRecord h182x (fThree 9 2137725 11723766197115460863279) (by decide +kernel)
theorem h184x : st 283 184 = (275684326953871470853670125157,446072556807305921589111422400) ∧ ∀ j ≤ 184, b 283 j < 2*10^60 :=
  stepRecord h183x (fThree 0 0 111518139201826480397277855598) (by decide +kernel)
theorem h185x : st 283 185 = (446072556807305921589111422400,721756883761177392442781547557) ∧ ∀ j ≤ 185, b 283 j < 2*10^60 :=
  stepRecord h184x (fThree 615 671 1738163822361417568214075) (by decide +kernel)
theorem h186x : st 283 186 = (721756883761177392442781547557,1167829440568483314031892969957) ∧ ∀ j ≤ 186, b 283 j < 2*10^60 :=
  stepRecord h185x (fThree 15 29 2215995143393706478238886089) (by decide +kernel)
theorem h187x : st 283 187 = (1167829440568483314031892969957,1889586324329660706474674517514) ∧ ∀ j ≤ 187, b 283 j < 2*10^60 :=
  stepRecord h186x (fThree 0 225 4162084414823041203688710389) (by decide +kernel)
theorem h188x : st 283 188 = (1889586324329660706474674517514,3057415764898144020506567487471) ∧ ∀ j ≤ 188, b 283 j < 2*10^60 :=
  stepRecord h187x (fThree 1 11 78395276023029333859142756087) (by decide +kernel)
theorem h189x : st 283 189 = (3057415764898144020506567487471,4947002089227804726981242004985) ∧ ∀ j ≤ 189, b 283 j < 2*10^60 :=
  stepRecord h188x (fThree 3 5805491 170424874828987123986927) (by decide +kernel)
theorem h190x : st 283 190 = (4947002089227804726981242004985,8004417854125948747487809492456) ∧ ∀ j ≤ 190, b 283 j < 2*10^60 :=
  stepRecord h189x (fThree 0 0 2001104463531487186871952373112) (by decide +kernel)
theorem h191x : st 283 191 = (8004417854125948747487809492456,3659) ∧ ∀ j ≤ 191, b 283 j < 2*10^60 :=
  stepRecord h190x (fTwo p7C pr105x) (by decide +kernel)
theorem h192x : st 283 192 = (3659,8004417854125948747487809496115) ∧ ∀ j ≤ 192, b 283 j < 2*10^60 :=
  stepRecord h191x (fThree 1 3 533627856941729916499187299739) (by decide +kernel)
theorem h193x : st 283 193 = (8004417854125948747487809496115,8004417854125948747487809499774) ∧ ∀ j ≤ 193, b 283 j < 2*10^60 :=
  stepRecord h192x (fThree 0 9 363837175187543124885809522715) (by decide +kernel)
theorem h194x : st 283 194 = (8004417854125948747487809499774,16008835708251897494975618995889) ∧ ∀ j ≤ 194, b 283 j < 2*10^60 :=
  stepRecord h193x (fThree 231 32115 2139286028945388580590147) (by decide +kernel)
theorem h195x : st 283 195 = (16008835708251897494975618995889,24013253562377846242463428495663) ∧ ∀ j ≤ 195, b 283 j < 2*10^60 :=
  stepRecord h194x (fThree 5 5 490066399232200943723743438685) (by decide +kernel)
theorem h196x : st 283 196 = (24013253562377846242463428495663,40022089270629743737439047491552) ∧ ∀ j ≤ 196, b 283 j < 2*10^60 :=
  stepRecord h195x (fThree 0 0 10005522317657435934359761872886) (by decide +kernel)
theorem h197x : st 283 197 = (40022089270629743737439047491552,64035342833007589979902475987215) ∧ ∀ j ≤ 197, b 283 j < 2*10^60 :=
  stepRecord h196x (fThree 3 51 241642803143424867848688588629) (by decide +kernel)
theorem h198x : st 283 198 = (64035342833007589979902475987215,104057432103637333717341523478767) ∧ ∀ j ≤ 198, b 283 j < 2*10^60 :=
  stepRecord h197x (fThree 261 2159 183089141774663070922561767) (by decide +kernel)
theorem h199x : st 283 199 = (104057432103637333717341523478767,168092774936644923697243999465982) ∧ ∀ j ≤ 199, b 283 j < 2*10^60 :=
  stepRecord h198x (fThree 0 13761 6106690944439617950201409555) (by decide +kernel)
theorem h200x : st 283 200 = (168092774936644923697243999465982,272150207040282257414585522944749) ∧ ∀ j ≤ 200, b 283 j < 2*10^60 :=
  stepRecord h199x (fThree 1 9811515 9245943892274159623314297) (by decide +kernel)
theorem h201x : st 283 201 = (272150207040282257414585522944749,151) ∧ ∀ j ≤ 201, b 283 j < 2*10^60 :=
  stepRecord h200x (fTwo pz pr114x) (by decide +kernel)
theorem h202x : st 283 202 = (151,272150207040282257414585522944900) ∧ ∀ j ≤ 202, b 283 j < 2*10^60 :=
  stepRecord h201x (fThree 0 0 68037551760070564353646380736223) (by decide +kernel)
theorem h203x : st 283 203 = (272150207040282257414585522944900,272150207040282257414585522945051) ∧ ∀ j ≤ 203, b 283 j < 2*10^60 :=
  stepRecord h202x (fThree 21 1123401 10532834341196860262372277) (by decide +kernel)
theorem h204x : st 283 204 = (272150207040282257414585522945051,544300414080564514829171045889951) ∧ ∀ j ≤ 204, b 283 j < 2*10^60 :=
  stepRecord h203x (fThree 1 1 60477823786729390536574560654437) (by decide +kernel)
theorem h205x : st 283 205 = (544300414080564514829171045889951,816450621120846772243756568835002) ∧ ∀ j ≤ 205, b 283 j < 2*10^60 :=
  stepRecord h204x (cofactor 0 408225310560423386121878284417499 (witness (by decide +kernel))) (by decide +kernel)
theorem h206x : st 283 206 = (816450621120846772243756568835002,1360751035201411287072927614724953) ∧ ∀ j ≤ 206, b 283 j < 2*10^60 :=
  stepRecord h205x (fThree 7235 7067 26598804601888010098232199) (by decide +kernel)
theorem h207x : st 283 207 = (1360751035201411287072927614724953,2177201656322258059316684183559955) ∧ ∀ j ≤ 207, b 283 j < 2*10^60 :=
  stepRecord h206x (fThree 3 15 25614137133203035991960990394821) (by decide +kernel)
theorem h208x : st 283 208 = (2177201656322258059316684183559955,3537952691523669346389611798284908) ∧ ∀ j ≤ 208, b 283 j < 2*10^60 :=
  stepRecord h207x (fThree 0 0 884488172880917336597402949571225) (by decide +kernel)
theorem h209x : st 283 209 = (3537952691523669346389611798284908,5715154347845927405706295981844863) ∧ ∀ j ≤ 209, b 283 j < 2*10^60 :=
  stepRecord h208x (fThree 9 3508241 148096778406687217030558029) (by decide +kernel)
theorem h210x : st 283 210 = (5715154347845927405706295981844863,9253107039369596752095907780129771) ∧ ∀ j ≤ 210, b 283 j < 2*10^60 :=
  stepRecord h209x (fThree 4001 10851 212986556944210131171912867) (by decide +kernel)
theorem h211x : st 283 211 = (9253107039369596752095907780129771,14968261387215524157802203761974634) ∧ ∀ j ≤ 211, b 283 j < 2*10^60 :=
  stepRecord h210x (fThree 0 147 50229065057770215294638267657631) (by decide +kernel)
theorem h212x : st 283 212 = (14968261387215524157802203761974634,24221368426585120909898111542104405) ∧ ∀ j ≤ 212, b 283 j < 2*10^60 :=
  stepRecord h211x (fThree 1 3 1614757895105674727326540769473625) (by decide +kernel)
theorem h213x : st 283 213 = (24221368426585120909898111542104405,2223442367) ∧ ∀ j ≤ 213, b 283 j < 2*10^60 :=
  stepRecord h212x (fTwo pr115x pr120x) (by decide +kernel)
theorem h214x : st 283 214 = (2223442367,24221368426585120909898113765546772) ∧ ∀ j ≤ 214, b 283 j < 2*10^60 :=
  stepRecord h213x (fThree 0 0 6055342106646280227474528441386691) (by decide +kernel)
theorem h215x : st 283 215 = (24221368426585120909898113765546772,11) ∧ ∀ j ≤ 215, b 283 j < 2*10^60 :=
  stepRecord h214x (fTwo p4 pr125x) (by decide +kernel)
theorem h216x : st 283 216 = (11,24221368426585120909898113765546783) ∧ ∀ j ≤ 216, b 283 j < 2*10^60 :=
  stepRecord h215x (fThree 8537 179767437 15779041947188519839521) (by decide +kernel)
theorem h217x : st 283 217 = (24221368426585120909898113765546783,24221368426585120909898113765546794) ∧ ∀ j ≤ 217, b 283 j < 2*10^60 :=
  stepRecord h216x (fThree 0 1 4036894737764186818316352294257797) (by decide +kernel)
theorem h218x : st 283 218 = (24221368426585120909898113765546794,48442736853170241819796227531093577) ∧ ∀ j ≤ 218, b 283 j < 2*10^60 :=
  stepRecord h217x (fThree 27 420807 3969590008373054317934578355) (by decide +kernel)
theorem h219x : st 283 219 = (48442736853170241819796227531093577,72664105279755362729694341296640371) ∧ ∀ j ≤ 219, b 283 j < 2*10^60 :=
  stepRecord h218x (fThree 279 29381 8800705237450633597984834875) (by decide +kernel)
theorem h220x : st 283 220 = (72664105279755362729694341296640371,121106842132925604549490568827733948) ∧ ∀ j ≤ 220, b 283 j < 2*10^60 :=
  stepRecord h219x (fThree 0 0 30276710533231401137372642206933485) (by decide +kernel)
theorem h221x : st 283 221 = (121106842132925604549490568827733948,193770947412680967279184910124374319) ∧ ∀ j ≤ 221, b 283 j < 2*10^60 :=
  stepRecord h220x (fThree 1 95 665879544373474114361460172248707) (by decide +kernel)
theorem h222x : st 283 222 = (193770947412680967279184910124374319,314877789545606571828675478952108267) ∧ ∀ j ≤ 222, b 283 j < 2*10^60 :=
  stepRecord h221x (fThree 81 5621 674676917620201392792244158461) (by decide +kernel)
theorem h223x : st 283 223 = (314877789545606571828675478952108267,508648736958287539107860389076482586) ∧ ∀ j ≤ 223, b 283 j < 2*10^60 :=
  stepRecord h222x (fThree 0 14867 17104335764284334491487671971095) (by decide +kernel)
theorem h224x : st 283 224 = (508648736958287539107860389076482586,56857892760470453) ∧ ∀ j ≤ 224, b 283 j < 2*10^60 :=
  stepRecord h223x (fTwo pr129x pr133x) (by decide +kernel)
theorem h225x : st 283 225 = (56857892760470453,508648736958287539164718281836953039) ∧ ∀ j ≤ 225, b 283 j < 2*10^60 :=
  stepRecord h224x (cofactor 5895 86255509065336194533613410520085 (witness (by decide +kernel))) (by decide +kernel)
theorem h226x : st 283 226 = (508648736958287539164718281836953039,508648736958287539221576174597423492) ∧ ∀ j ≤ 226, b 283 j < 2*10^60 :=
  stepRecord h225x (fThree 0 0 127162184239571884805394043649355871) (by decide +kernel)
theorem h227x : st 283 227 = (508648736958287539221576174597423492,1017297473916575078386294456434376531) ∧ ∀ j ≤ 227, b 283 j < 2*10^60 :=
  stepRecord h226x (fThree 2151 15471 30537213871001010987099337097) (by decide +kernel)
theorem h228x : st 283 228 = (1017297473916575078386294456434376531,1525946210874862617607870631031800023) ∧ ∀ j ≤ 228, b 283 j < 2*10^60 :=
  stepRecord h227x (fThree 5 11 16768639679943545248438138802547251) (by decide +kernel)
theorem h229x : st 283 229 = (1525946210874862617607870631031800023,2543243684791437695994165087466176554) ∧ ∀ j ≤ 229, b 283 j < 2*10^60 :=
  stepRecord h228x (fThree 0 41945 30314965132088560516773131421389) (by decide +kernel)
theorem h230x : st 283 230 = (2543243684791437695994165087466176554,4069189895666300313602035718497976577) ∧ ∀ j ≤ 230, b 283 j < 2*10^60 :=
  stepRecord h229x (fThree 1 1 452132210629588923733559524277552951) (by decide +kernel)
theorem h231x : st 283 231 = (4069189895666300313602035718497976577,6612433580457738009596200805964153131) ∧ ∀ j ≤ 231, b 283 j < 2*10^60 :=
  stepRecord h230x (fThree 2015 7855709 417320699343169252444765011) (by decide +kernel)
theorem h232x : st 283 232 = (6612433580457738009596200805964153131,10681623476124038323198236524462129708) ∧ ∀ j ≤ 232, b 283 j < 2*10^60 :=
  stepRecord h231x (fThree 0 0 2670405869031009580799559131115532425) (by decide +kernel)
theorem h233x : st 283 233 = (10681623476124038323198236524462129708,17294057056581776332794437330426282839) ∧ ∀ j ≤ 233, b 283 j < 2*10^60 :=
  stepRecord h232x (fThree 87 14141 13739323186506507235321429770255) (by decide +kernel)
theorem h234x : st 283 234 = (17294057056581776332794437330426282839,27975680532705814655992673854888412547) ∧ ∀ j ≤ 234, b 283 j < 2*10^60 :=
  stepRecord h233x (fThree 1 17 490801412854487976420924102717340569) (by decide +kernel)
theorem h235x : st 283 235 = (27975680532705814655992673854888412547,45269737589287590988787111185314695386) ∧ ∀ j ≤ 235, b 283 j < 2*10^60 :=
  stepRecord h234x (fThree 0 11 1741143753434138114953350430204411359) (by decide +kernel)
theorem h236x : st 283 236 = (45269737589287590988787111185314695386,73245418121993405644779785040203107933) ∧ ∀ j ≤ 236, b 283 j < 2*10^60 :=
  stepRecord h235x (fThree 5 27 360814867596026628792018645518241909) (by decide +kernel)
theorem h237x : st 283 237 = (73245418121993405644779785040203107933,118515155711280996633566896225517803319) ∧ ∀ j ≤ 237, b 283 j < 2*10^60 :=
  stepRecord h236x (fThree 35 489 6523650339146859505343033865003455) (by decide +kernel)
theorem h238x : st 283 238 = (118515155711280996633566896225517803319,191760573833274402278346681265720911252) ∧ ∀ j ≤ 238, b 283 j < 2*10^60 :=
  stepRecord h237x (fThree 0 0 47940143458318600569586670316430227811) (by decide +kernel)
theorem h239x : st 283 239 = (191760573833274402278346681265720911252,73) ∧ ∀ j ≤ 239, b 283 j < 2*10^60 :=
  stepRecord h238x (fTwo pk pr141x) (by decide +kernel)
theorem h240x : st 283 240 = (73,191760573833274402278346681265720911325) ∧ ∀ j ≤ 240, b 283 j < 2*10^60 :=
  stepRecord h239x (fThree 3 3 7670422953330976091133867250628836451) (by decide +kernel)
theorem h241x : st 283 241 = (191760573833274402278346681265720911325,191760573833274402278346681265720911398) ∧ ∀ j ≤ 241, b 283 j < 2*10^60 :=
  stepRecord h240x (fThree 0 15641 6129277435059592222666581898156391) (by decide +kernel)
theorem h242x : st 283 242 = (191760573833274402278346681265720911398,383521147666548804556693362531441822723) ∧ ∀ j ≤ 242, b 283 j < 2*10^60 :=
  stepRecord h241x (fThree 1 15 7520022503265662834444967892773369071) (by decide +kernel)
theorem h243x : st 283 243 = (383521147666548804556693362531441822723,575281721499823206835040043797162734121) ∧ ∀ j ≤ 243, b 283 j < 2*10^60 :=
  stepRecord h242x (fThree 21 21 1087489076559212111219357360675165847) (by decide +kernel)
theorem h244x : st 283 244 = (575281721499823206835040043797162734121,958802869166372011391733406328604556844) ∧ ∀ j ≤ 244, b 283 j < 2*10^60 :=
  stepRecord h243x (fThree 0 0 239700717291593002847933351582151139209) (by decide +kernel)
theorem h245x : st 283 245 = (958802869166372011391733406328604556844,1534084590666195218226773450125767290965) ∧ ∀ j ≤ 245, b 283 j < 2*10^60 :=
  stepRecord h244x (fThree 3 69 4321365044130127375286685775002161381) (by decide +kernel)
theorem h246x : st 283 246 = (1534084590666195218226773450125767290965,2492887459832567229618506856454371847809) ∧ ∀ j ≤ 246, b 283 j < 2*10^60 :=
  stepRecord h245x (fThree 1 1 276987495536951914402056317383819094199) (by decide +kernel)
theorem h247x : st 283 247 = (2492887459832567229618506856454371847809,4026972050498762447845280306580139138774) ∧ ∀ j ≤ 247, b 283 j < 2*10^60 :=
  stepRecord h246x (fThree 0 27 69430552594806249100780694941036881701) (by decide +kernel)
theorem h248x : st 283 248 = (4026972050498762447845280306580139138774,6519859510331329677463787163034510986583) ∧ ∀ j ≤ 248, b 283 j < 2*10^60 :=
  stepRecord h247x (fThree 17 95 3537634026224270036605418970718671179) (by decide +kernel)
theorem h249x : st 283 249 = (6519859510331329677463787163034510986583,10546831560830092125309067469614650125357) ∧ ∀ j ≤ 249, b 283 j < 2*10^60 :=
  stepRecord h248x (fThree 2901 9419 385636356068011738615513296316037) (by decide +kernel)
theorem h250x : st 283 250 = (10546831560830092125309067469614650125357,17066691071161421802772854632649161111940) ∧ ∀ j ≤ 250, b 283 j < 2*10^60 :=
  stepRecord h249x (fThree 0 0 4266672767790355450693213658162290277983) (by decide +kernel)
theorem h251x : st 283 251 = (17066691071161421802772854632649161111940,27613522631991513928081922102263811237297) ∧ ∀ j ≤ 251, b 283 j < 2*10^60 :=
  stepRecord h250x (fThree 15 4894929108957 331838280912474097642243197) (by decide +kernel)
theorem h252x : st 283 252 = (27613522631991513928081922102263811237297,44680213703152935730854776734912972349237) ∧ ∀ j ≤ 252, b 283 j < 2*10^60 :=
  stepRecord h251x (fThree 5 5 911841095982712974099077076222713721411) (by decide +kernel)
theorem h253x : st 283 253 = (44680213703152935730854776734912972349237,72293736335144449658936698837176783586534) ∧ ∀ j ≤ 253, b 283 j < 2*10^60 :=
  stepRecord h252x (fThree 0 39 881630930916395727548008522404594921785) (by decide +kernel)
theorem h254x : st 283 254 = (72293736335144449658936698837176783586534,116973950038297385389791475572089755935771) ∧ ∀ j ≤ 254, b 283 j < 2*10^60 :=
  stepRecord h253x (fThree 1 9 3544665152675678345145196229457265331385) (by decide +kernel)
theorem h255x : st 283 255 = (116973950038297385389791475572089755935771,189267686373441835048728174409266539522305) ∧ ∀ j ≤ 255, b 283 j < 2*10^60 :=
  stepRecord h254x (cofactor 3 37853537274688367009745634881853307904459 (witness (by decide +kernel))) (by decide +kernel)
theorem h256x : st 283 256 = (189267686373441835048728174409266539522305,306241636411739220438519649981356295458076) ∧ ∀ j ≤ 256, b 283 j < 2*10^60 :=
  stepRecord h255x (fThree 0 0 76560409102934805109629912495339073864517) (by decide +kernel)
theorem h257x : st 283 257 = (306241636411739220438519649981356295458076,59) ∧ ∀ j ≤ 257, b 283 j < 2*10^60 :=
  stepRecord h256x (fTwo pg pr153x) (by decide +kernel)
theorem h258x : st 283 258 = (59,306241636411739220438519649981356295458135) ∧ ∀ j ≤ 258, b 283 j < 2*10^60 :=
  stepRecord h257x (fThree 1 3 20416109094115948029234643332090419697207) (by decide +kernel)
theorem h259x : st 283 259 = (306241636411739220438519649981356295458135,306241636411739220438519649981356295458194) ∧ ∀ j ≤ 259, b 283 j < 2*10^60 :=
  stepRecord h258x (fThree 0 5 21874402600838515745608546427239735389869) (by decide +kernel)
theorem h260x : st 283 260 = (306241636411739220438519649981356295458194,612483272823478440877039299962712590916329) ∧ ∀ j ≤ 260, b 283 j < 2*10^60 :=
  stepRecord h259x (fThree 27 101 205049639378466167016082792086612852665) (by decide +kernel)
theorem h261x : st 283 261 = (612483272823478440877039299962712590916329,918724909235217661315558949944068886374523) ∧ ∀ j ≤ 261, b 283 j < 2*10^60 :=
  stepRecord h260x (fThree 9 651 127902674263569213603725316712246816979) (by decide +kernel)
theorem h262x : st 283 262 = (918724909235217661315558949944068886374523,1531208182058696102192598249906781477290852) ∧ ∀ j ≤ 262, b 283 j < 2*10^60 :=
  stepRecord h261x (fThree 0 0 382802045514674025548149562476695369322711) (by decide +kernel)
theorem h263x : st 283 263 = (1531208182058696102192598249906781477290852,2449933091293913763508157199850850363665375) ∧ ∀ j ≤ 263, b 283 j < 2*10^60 :=
  stepRecord h262x (fThree 3 3 97997323651756550540326287994034014546613) (by decide +kernel)
theorem h264x : st 283 264 = (2449933091293913763508157199850850363665375,4611610131833) ∧ ∀ j ≤ 264, b 283 j < 2*10^60 :=
  stepRecord h263x (fTwo pr156x pr164x) (by decide +kernel)
theorem h265x : st 283 265 = (4611610131833,2449933091293913763508157199855461973797208) ∧ ∀ j ≤ 265, b 283 j < 2*10^60 :=
  stepRecord h264x (fThree 0 0 612483272823478440877039299963865493449300) (by decide +kernel)
theorem h266x : st 283 266 = (2449933091293913763508157199855461973797208,2449933091293913763508157199860073583929041) ∧ ∀ j ≤ 266, b 283 j < 2*10^60 :=
  stepRecord h265x (fThree 20321147 65025477 1854054104688117595493878769) (by decide +kernel)
theorem h267x : st 283 267 = (2449933091293913763508157199860073583929041,4899866182587827527016314399715535557726249) ∧ ∀ j ≤ 267, b 283 j < 2*10^60 :=
  stepRecord h266x (cofactor 15549 315083671956004599512334537953542251797 (witness (by decide +kernel))) (by decide +kernel)
theorem h268x : st 283 268 = (4899866182587827527016314399715535557726249,7349799273881741290524471599575609141655290) ∧ ∀ j ≤ 268, b 283 j < 2*10^60 :=
  stepRecord h267x (fThree 0 3 734979927388174129052447159957560914165527) (by decide +kernel)
theorem h269x : st 283 269 = (7349799273881741290524471599575609141655290,12249665456469568817540785999291144699381539) ∧ ∀ j ≤ 269, b 283 j < 2*10^60 :=
  stepRecord h268x (fThree 1 1 1361073939607729868615642888810127188820169) (by decide +kernel)
theorem h270x : st 283 270 = (12249665456469568817540785999291144699381539,19599464730351310108065257598866753841036829) ∧ ∀ j ≤ 270, b 283 j < 2*10^60 :=
  stepRecord h269x (fThree 5 21 121735805778579565888604084465010893422587) (by decide +kernel)
theorem h271x : st 283 271 = (19599464730351310108065257598866753841036829,31849130186820878925606043598157898540418368) ∧ ∀ j ≤ 271, b 283 j < 2*10^60 :=
  stepRecord h270x (fThree 0 0 7962282546705219731401510899539474635104590) (by decide +kernel)
theorem h272x : st 283 272 = (31849130186820878925606043598157898540418368,51448594917172189033671301197024652381455197) ∧ ∀ j ≤ 272, b 283 j < 2*10^60 :=
  stepRecord h271x (fThree 55719 14995661 61572805851969410851493689890137) (by decide +kernel)
theorem h273x : st 283 273 = (51448594917172189033671301197024652381455197,83297725103993067959277344795182550921873565) ∧ ∀ j ≤ 273, b 283 j < 2*10^60 :=
  stepRecord h272x (fThree 1 3 5553181673599537863951822986345503394791569) (by decide +kernel)
theorem h274x : st 283 274 = (83297725103993067959277344795182550921873565,134746320021165256992948645992207203303328762) ∧ ∀ j ≤ 274, b 283 j < 2*10^60 :=
  stepRecord h273x (fThree 0 69 948917746627924345020765112621177488051609) (by decide +kernel)
theorem h275x : st 283 275 = (134746320021165256992948645992207203303328762,218044045125158324952225990787389754225202327) ∧ ∀ j ≤ 275, b 283 j < 2*10^60 :=
  stepRecord h274x (fThree 107 217979 9176965348893017523420461011789629261) (by decide +kernel)
theorem h276x : st 283 276 = (218044045125158324952225990787389754225202327,12710879297) ∧ ∀ j ≤ 276, b 283 j < 2*10^60 :=
  stepRecord h275x (fTwo pr167x pr177x) (by decide +kernel)
theorem h277x : st 283 277 = (12710879297,218044045125158324952225990787389766936081624) ∧ ∀ j ≤ 277, b 283 j < 2*10^60 :=
  stepRecord h276x (fThree 0 0 54511011281289581238056497696847441734020404) (by decide +kernel)
theorem h278x : st 283 278 = (218044045125158324952225990787389766936081624,218044045125158324952225990787389779646960921) ∧ ∀ j ≤ 278, b 283 j < 2*10^60 :=
  stepRecord h277x (fThree 1 17 3825334125002777630740806855919118941174751) (by decide +kernel)
theorem h279x : st 283 279 = (218044045125158324952225990787389779646960921,436088090250316649904451981574779546583042545) ∧ ∀ j ≤ 279, b 283 j < 2*10^60 :=
  stepRecord h278x (fThree 3 23397 3727407925555080558181563157184320240889) (by decide +kernel)
theorem h280x : st 283 280 = (436088090250316649904451981574779546583042545,654132135375474974856677972362169326230003466) ∧ ∀ j ≤ 280, b 283 j < 2*10^60 :=
  stepRecord h279x (fThree 0 1497 218189504795021672734048689913999108148765) (by decide +kernel)
theorem h281x : st 283 281 = (654132135375474974856677972362169326230003466,1090220225625791624761129953936948872813046011) ∧ ∀ j ≤ 281, b 283 j < 2*10^60 :=
  stepRecord h280x (cofactor 10985 99228199292417550264961313728674694895151 (witness (by decide +kernel))) (by decide +kernel)
theorem h282x : st 283 282 = (1090220225625791624761129953936948872813046011,1744352361001266599617807926299118199043049477) ∧ ∀ j ≤ 282, b 283 j < 2*10^60 :=
  stepRecord h281x (fThree 1 1 193816929000140733290867547366568688782561051) (by decide +kernel)
theorem h283x : st 283 283 = (1744352361001266599617807926299118199043049477,2834572586627058224378937880236067071856095488) ∧ ∀ j ≤ 283, b 283 j < 2*10^60 :=
  stepRecord h282x (fThree 0 0 708643146656764556094734470059016767964023870) (by decide +kernel)
theorem h284x : st 283 284 = (2834572586627058224378937880236067071856095488,4578924947628324823996745806535185270899144965) ∧ ∀ j ≤ 284, b 283 j < 2*10^60 :=
  stepRecord h283x (cofactor 3 915784989525664964799349161307037054179828991 (witness (by decide +kernel))) (by decide +kernel)
theorem h285x : st 283 285 = (4578924947628324823996745806535185270899144965,7413497534255383048375683686771252342755240453) ∧ ∀ j ≤ 285, b 283 j < 2*10^60 :=
  stepRecord h284x (fThree 5 5 151295868046028225477054769117780660056229395) (by decide +kernel)
theorem h286x : st 283 286 = (7413497534255383048375683686771252342755240453,11992422481883707872372429493306437613654385418) ∧ ∀ j ≤ 286, b 283 j < 2*10^60 :=
  stepRecord h285x (fThree 0 1 1998737080313951312062071582217739602275730901) (by decide +kernel)
theorem h287x : st 283 287 = (11992422481883707872372429493306437613654385418,986395166464063) ∧ ∀ j ≤ 287, b 283 j < 2*10^60 :=
  stepRecord h286x (fTwo pr179x pr188x) (by decide +kernel)
theorem h288x : st 283 288 = (986395166464063,11992422481883707872372429493307424008820849481) ∧ ∀ j ≤ 288, b 283 j < 2*10^60 :=
  stepRecord h287x (cofactor 297249 40344431076375547508241955429275003309729 (witness (by decide +kernel))) (by decide +kernel)
theorem h289x : st 283 289 = (11992422481883707872372429493307424008820849481,11992422481883707872372429493308410403987313544) ∧ ∀ j ≤ 289, b 283 j < 2*10^60 :=
  stepRecord h288x (fThree 0 0 2998105620470926968093107373327102600996828384) (by decide +kernel)
theorem h290x : st 283 290 = (11992422481883707872372429493308410403987313544,23984844963767415744744858986615834412808163025) ∧ ∀ j ≤ 290, b 283 j < 2*10^60 :=
  stepRecord h289x (fThree 1 3 1598989664251161049649657265774388960853877533) (by decide +kernel)
theorem h291x : st 283 291 = (23984844963767415744744858986615834412808163025,35977267445651123617117288479924244816795476569) ∧ ∀ j ≤ 291, b 283 j < 2*10^60 :=
  stepRecord h290x (fThree 11 575 4796329482155862367299998464194673352459067) (by decide +kernel)
theorem h292x : st 283 292 = (35977267445651123617117288479924244816795476569,59962112409418539361862147466540079229603639594) ∧ ∀ j ≤ 292, b 283 j < 2*10^60 :=
  stepRecord h291x (fThree 0 5 4283008029244181382990153390467148516400259969) (by decide +kernel)
theorem h293x : st 283 293 = (59962112409418539361862147466540079229603639594,4217) ∧ ∀ j ≤ 293, b 283 j < 2*10^60 :=
  stepRecord h292x (fTwo p8i pr197x) (by decide +kernel)
theorem h294x : st 283 294 = (4217,59962112409418539361862147466540079229603643811) ∧ ∀ j ≤ 294, b 283 j < 2*10^60 :=
  stepRecord h293x (fThree 9 27 187969004418239935303643095506395232694682267) (by decide +kernel)
theorem h295x : st 283 295 = (59962112409418539361862147466540079229603643811,59962112409418539361862147466540079229603648028) ∧ ∀ j ≤ 295, b 283 j < 2*10^60 :=
  stepRecord h294x (fThree 0 0 14990528102354634840465536866635019807400912005) (by decide +kernel)
theorem h296x : st 283 296 = (59962112409418539361862147466540079229603648028,119924224818837078723724294933080158459207291839) ∧ ∀ j ≤ 296, b 283 j < 2*10^60 :=
  stepRecord h295x (fThree 15 785 8963616474985954011788944983412822965782739) (by decide +kernel)
theorem h297x : st 283 297 = (119924224818837078723724294933080158459207291839,179886337228255618085586442399620237688810939867) ∧ ∀ j ≤ 297, b 283 j < 2*10^60 :=
  stepRecord h296x (fThree 1541 108949557 1070056664509686495707350704974176089) (by decide +kernel)
theorem h298x : st 283 298 = (179886337228255618085586442399620237688810939867,299810562047092696809310737332700396148018231706) ∧ ∀ j ≤ 298, b 283 j < 2*10^60 :=
  stepRecord h297x (fThree 0 21 6517620914067232539332842115928269481478657209) (by decide +kernel)
theorem h299x : st 283 299 = (299810562047092696809310737332700396148018231706,479696899275348314894897179732320633836829171573) ∧ ∀ j ≤ 299, b 283 j < 2*10^60 :=
  stepRecord h298x (cofactor 1 159898966425116104964965726577440211278943057189 (witness (by decide +kernel))) (by decide +kernel)
theorem h300x : st 283 300 = (479696899275348314894897179732320633836829171573,779507461322441011704207917065021029984847403279) ∧ ∀ j ≤ 300, b 283 j < 2*10^60 :=
  stepRecord h299x (fThree 5 5 15908315537192673708249141164592265918058110269) (by decide +kernel)
theorem h301x : st 283 301 = (779507461322441011704207917065021029984847403279,1259204360597789326599105096797341663821676574852) ∧ ∀ j ≤ 301, b 283 j < 2*10^60 :=
  stepRecord h300x (fThree 0 0 314801090149447331649776274199335415955419143711) (by decide +kernel)
theorem h302x : st 283 302 = (1259204360597789326599105096797341663821676574852,2038711821920230338303313013862362693806523978131) ∧ ∀ j ≤ 302, b 283 j < 2*10^60 :=
  stepRecord h301x (fThree 309 39744419 164937450688819554511431139815057167199) (by decide +kernel)
theorem h303x : st 283 303 = (2038711821920230338303313013862362693806523978131,3297916182518019664902418110659704357628200552983) ∧ ∀ j ≤ 303, b 283 j < 2*10^60 :=
  stepRecord h302x (fThree 1 21479 51175708494607942909275144091052625694461779) (by decide +kernel)
theorem h304x : st 283 304 = (3297916182518019664902418110659704357628200552983,5336628004438250003205731124522067051434724531114) ∧ ∀ j ≤ 304, b 283 j < 2*10^60 :=
  stepRecord h303x (fThree 0 9 242574000201738636509351414751003047792487478685) (by decide +kernel)
theorem h305x : st 283 305 = (5336628004438250003205731124522067051434724531114,8634544186956269668108149235181771409062925084097) ∧ ∀ j ≤ 305, b 283 j < 2*10^60 :=
  stepRecord h304x (fThree 15 107 4659764806776184386458796133395451381037736147) (by decide +kernel)
theorem h306x : st 283 306 = (8634544186956269668108149235181771409062925084097,13971172191394519671313880359703838460497649615211) ∧ ∀ j ≤ 306, b 283 j < 2*10^60 :=
  stepRecord h305x (cofactor 18425 758190274672736727156557245330430263227744591 (witness (by decide +kernel))) (by decide +kernel)
theorem h307x : st 283 307 = (13971172191394519671313880359703838460497649615211,22605716378350789339422029594885609869560574699308) ∧ ∀ j ≤ 307, b 283 j < 2*10^60 :=
  stepRecord h306x (fThree 0 0 5651429094587697334855507398721402467390143674825) (by decide +kernel)
theorem h308x : st 283 308 = (22605716378350789339422029594885609869560574699308,36576888569745309010735909954589448330058224314519) ∧ ∀ j ≤ 308, b 283 j < 2*10^60 :=
  stepRecord h307x (fThree 5 17 275014199772521120381473007177364273158332513641) (by decide +kernel)
theorem h309x : st 283 309 = (36576888569745309010735909954589448330058224314519,59182604948096098350157939549475058199618799013827) ∧ ∀ j ≤ 309, b 283 j < 2*10^60 :=
  stepRecord h308x (fThree 41 7226837 190448361995572783266035603933444317126749) (by decide +kernel)
theorem h310x : st 283 310 = (59182604948096098350157939549475058199618799013827,95759493517841407360893849504064506529677023328346) ∧ ∀ j ≤ 310, b 283 j < 2*10^60 :=
  stepRecord h309x (fThree 0 269199 177858725483637518733017056964989926727012571) (by decide +kernel)
theorem h311x : st 283 311 = (95759493517841407360893849504064506529677023328346,154942098465937505711051789053539564729295822342173) ∧ ∀ j ≤ 311, b 283 j < 2*10^60 :=
  stepRecord h310x (fThree 1 51 974478606704009469880828861971946947982992593345) (by decide +kernel)
theorem h312x : st 283 312 = (154942098465937505711051789053539564729295822342173,250701591983778913071945638557604071258972845670519) ∧ ∀ j ≤ 312, b 283 j < 2*10^60 :=
  stepRecord h311x (fThree 57 841155 5051589091155153124580355322079357709113711) (by decide +kernel)
theorem h313x : st 283 313 = (250701591983778913071945638557604071258972845670519,405643690449716418782997427611143635988268668012692) ∧ ∀ j ≤ 313, b 283 j < 2*10^60 :=
  stepRecord h312x (fThree 0 0 101410922612429104695749356902785908997067167003171) (by decide +kernel)
theorem h314x : st 283 314 = (405643690449716418782997427611143635988268668012692,656345282433495331854943066168747707247241513683211) ∧ ∀ j ≤ 314, b 283 j < 2*10^60 :=
  stepRecord h313x (fThree 9 15 3509867820499975036657449551704533193835516115951) (by decide +kernel)
theorem h315x : st 283 315 = (656345282433495331854943066168747707247241513683211,3) ∧ ∀ j ≤ 315, b 283 j < 2*10^60 :=
  stepRecord h314x (fTwo p1 pr208x) (by decide +kernel)
theorem h316x : st 283 316 = (3,656345282433495331854943066168747707247241513683214) ∧ ∀ j ≤ 316, b 283 j < 2*10^60 :=
  stepRecord h315x (fThree 0 399 818385638944507895080976391731605620009029318805) (by decide +kernel)
theorem h317x : st 283 317 = (656345282433495331854943066168747707247241513683214,656345282433495331854943066168747707247241513683217) ∧ ∀ j ≤ 317, b 283 j < 2*10^60 :=
  stepRecord h316x (fThree 3467 730235 259098103417145446942706942045682117367287) (by decide +kernel)
theorem h318x : st 283 318 = (656345282433495331854943066168747707247241513683217,1312690564866990663709886132337495414494483027366431) ∧ ∀ j ≤ 318, b 283 j < 2*10^60 :=
  stepRecord h317x (fThree 29241 4832031 9289889491490375032580266610764656313547) (by decide +kernel)
theorem h319x : st 283 319 = (1312690564866990663709886132337495414494483027366431,1969035847300485995564829198506243121741724541049648) ∧ ∀ j ≤ 319, b 283 j < 2*10^60 :=
  stepRecord h318x (fThree 0 0 492258961825121498891207299626560780435431135262410) (by decide +kernel)
theorem h320x : st 283 320 = (1969035847300485995564829198506243121741724541049648,3281726412167476659274715330843738536236207568416079) ∧ ∀ j ≤ 320, b 283 j < 2*10^60 :=
  stepRecord h319x (fThree 49829 28624365 2300736478363159606926818266303690315125) (by decide +kernel)
theorem h321x : st 283 321 = (3281726412167476659274715330843738536236207568416079,5250762259467962654839544529349981657977932109465727) ∧ ∀ j ≤ 321, b 283 j < 2*10^60 :=
  stepRecord h320x (fThree 5 5 107158413458529850098766214884693503224039430805421) (by decide +kernel)
theorem h322x : st 283 322 = (5250762259467962654839544529349981657977932109465727,8532488671635439314114259860193720194214139677881806) ∧ ∀ j ≤ 322, b 283 j < 2*10^60 :=
  stepRecord h321x (fThree 0 951 4476646732232654414540535078800482788150125749149) (by decide +kernel)
theorem h323x : st 283 323 = (8532488671635439314114259860193720194214139677881806,13783250931103401968953804389543701852192071787347533) ∧ ∀ j ≤ 323, b 283 j < 2*10^60 :=
  stepRecord h322x (fThree 1 1 1531472325678155774328200487727077983576896865260835) (by decide +kernel)
theorem h324x : st 283 324 = (13783250931103401968953804389543701852192071787347533,22315739602738841283068064249737422046406211465229339) ∧ ∀ j ≤ 324, b 283 j < 2*10^60 :=
  stepRecord h323x (fThree 9 77 25679792408215007230227922036521774506796560949629) (by decide +kernel)
theorem h325x : st 283 325 = (22315739602738841283068064249737422046406211465229339,36098990533842243252021868639281123898598283252576872) ∧ ∀ j ≤ 325, b 283 j < 2*10^60 :=
  stepRecord h324x (fThree 0 0 9024747633460560813005467159820280974649570813144216) (by decide +kernel)
theorem h326x : st 283 326 = (36098990533842243252021868639281123898598283252576872,58414730136581084535089932889018545945004494717806211) ∧ ∀ j ≤ 326, b 283 j < 2*10^60 :=
  stepRecord h325x (fThree 17 21 133672151342290811293111974574413148615570926127701) (by decide +kernel)
theorem h327x : st 283 327 = (58414730136581084535089932889018545945004494717806211,94513720670423327787111801528299669843602777970383083) ∧ ∀ j ≤ 327, b 283 j < 2*10^60 :=
  stepRecord h326x (fThree 1 3035 10373583653871510019439337232828412890308723298251) (by decide +kernel)
theorem h328x : st 283 328 = (94513720670423327787111801528299669843602777970383083,152928450807004412322201734417318215788607272688189294) ∧ ∀ j ≤ 328, b 283 j < 2*10^60 :=
  stepRecord h327x (fThree 0 1985535 38510602120989035289244605972419102688241839029) (by decide +kernel)
theorem h329x : st 283 329 = (152928450807004412322201734417318215788607272688189294,247442171477427740109313535945617885632210050658572377) ∧ ∀ j ≤ 329, b 283 j < 2*10^60 :=
  stepRecord h328x (fThree 5 165 211669949937919367073835360090348918419341360700231) (by decide +kernel)
theorem h330x : st 283 330 = (247442171477427740109313535945617885632210050658572377,400370622284432152431515270362936101420817323346761671) ∧ ∀ j ≤ 330, b 283 j < 2*10^60 :=
  stepRecord h329x (fThree 57 13035 520514132897414727615554777423494930882270309335) (by decide +kernel)
theorem h331x : st 283 331 = (400370622284432152431515270362936101420817323346761671,647812793761859892540828806308553987053027374005334048) ∧ ∀ j ≤ 331, b 283 j < 2*10^60 :=
  stepRecord h330x (fThree 0 0 161953198440464973135207201577138496763256843501333510) (by decide +kernel)
theorem h332x : st 283 332 = (647812793761859892540828806308553987053027374005334048,1048183416046292044972344076671490088473844697352095719) ∧ ∀ j ≤ 332, b 283 j < 2*10^60 :=
  stepRecord h331x (fThree 15 155 392725146514159627190837046336264551694958672668449) (by decide +kernel)
theorem h333x : st 283 333 = (1048183416046292044972344076671490088473844697352095719,39960689) ∧ ∀ j ≤ 333, b 283 j < 2*10^60 :=
  stepRecord h332x (fTwo pr210x pr221x) (by decide +kernel)
theorem h334x : st 283 334 = (39960689,1048183416046292044972344076671490088473844697392056408) ∧ ∀ j ≤ 334, b 283 j < 2*10^60 :=
  stepRecord h333x (fThree 0 0 262045854011573011243086019167872522118461174348014100) (by decide +kernel)
theorem h335x : st 283 335 = (1048183416046292044972344076671490088473844697392056408,1048183416046292044972344076671490088473844697432017097) ∧ ∀ j ≤ 335, b 283 j < 2*10^60 :=
  stepRecord h334x (fThree 1 23432609 14910607785680848013797865955149571800795690207) (by decide +kernel)
theorem h336x : st 283 336 = (1048183416046292044972344076671490088473844697432017097,2096366832092584089944688153342980176947689394824073505) ∧ ∀ j ≤ 336, b 283 j < 2*10^60 :=
  stepRecord h335x (fThree 3 4683119 89528621280235299918353087752504373769018113979) (by decide +kernel)
theorem h337x : st 283 337 = (2096366832092584089944688153342980176947689394824073505,3144550248138876134917032230014470265421534092256090602) ∧ ∀ j ≤ 337, b 283 j < 2*10^60 :=
  stepRecord h336x (fThree 0 104367 15064579751357568506534661777033746923998189559427) (by decide +kernel)
theorem h338x : st 283 338 = (3144550248138876134917032230014470265421534092256090602,5240917080231460224861720383357450442369223487080164107) ∧ ∀ j ≤ 338, b 283 j < 2*10^60 :=
  stepRecord h337x (fThree 27 880821 205173205773090668881955906807589095353856308719) (by decide +kernel)
theorem h339x : st 283 339 = (5240917080231460224861720383357450442369223487080164107,8385467328370336359778752613371920707790757579336254709) ∧ ∀ j ≤ 339, b 283 j < 2*10^60 :=
  stepRecord h338x (fThree 1 1 931718592041148484419861401485768967532306397704028299) (by decide +kernel)
theorem h340x : st 283 340 = (8385467328370336359778752613371920707790757579336254709,13626384408601796584640472996729371150159981066416418816) ∧ ∀ j ≤ 340, b 283 j < 2*10^60 :=
  stepRecord h339x (fThree 0 0 3406596102150449146160118249182342787539995266604104702) (by decide +kernel)
theorem h341x : st 283 341 = (13626384408601796584640472996729371150159981066416418816,22011851736972132944419225610101291857950738645752673525) ∧ ∀ j ≤ 341, b 283 j < 2*10^60 :=
  stepRecord h340x (fThree 3 3 880474069478885317776769024404051674318029545830106939) (by decide +kernel)
theorem h342x : st 283 342 = (22011851736972132944419225610101291857950738645752673525,35638236145573929529059698606830663008110719712169092341) ∧ ∀ j ≤ 342, b 283 j < 2*10^60 :=
  stepRecord h341x (fThree 45 429 1759304741352319175053546853276924668416385432797011) (by decide +kernel)
theorem h343x : st 283 343 = (35638236145573929529059698606830663008110719712169092341,57650087882546062473478924216931954866061458357921765866) ∧ ∀ j ≤ 343, b 283 j < 2*10^60 :=
  stepRecord h342x (fThree 0 1 9608347980424343745579820702821992477676909726320294309) (by decide +kernel)
theorem h344x : st 283 344 = (57650087882546062473478924216931954866061458357921765866,93288324028119992002538622823762617874172178070090858207) ∧ ∀ j ≤ 344, b 283 j < 2*10^60 :=
  stepRecord h343x (fThree 17 15972901499 307390100079581263900470097695919508681789351) (by decide +kernel)
theorem h345x : st 283 345 = (93288324028119992002538622823762617874172178070090858207,150938411910666054476017547040694572740233636428012624073) ∧ ∀ j ≤ 345, b 283 j < 2*10^60 :=
  stepRecord h344x (fThree 52175 341399447 8473402867333823169722490058932779676223199) (by decide +kernel)
theorem h346x : st 283 346 = (150938411910666054476017547040694572740233636428012624073,244226735938786046478556169864457190614405814498103482280) ∧ ∀ j ≤ 346, b 283 j < 2*10^60 :=
  stepRecord h345x (fThree 0 0 61056683984696511619639042466114297653601453624525870568) (by decide +kernel)
theorem h347x : st 283 347 = (244226735938786046478556169864457190614405814498103482280,395165147849452100954573716905151763354639450926116106353) ∧ ∀ j ≤ 347, b 283 j < 2*10^60 :=
  stepRecord h346x (fThree 1 5 18817387992831052426408272233578655397839973853624576491) (by decide +kernel)
theorem h348x : st 283 348 = (395165147849452100954573716905151763354639450926116106353,639391883788238147433129886769608953969045265424219588633) ∧ ∀ j ≤ 348, b 283 j < 2*10^60 :=
  stepRecord h347x (fThree 51 65 180059668766048478578746799991441552793310409863198981) (by decide +kernel)
theorem h349x : st 283 349 = (639391883788238147433129886769608953969045265424219588633,1034557031637690248387703603674760717323684716350335694986) ∧ ∀ j ≤ 349, b 283 j < 2*10^60 :=
  stepRecord h348x (fThree 0 2375 217618222893918857464809340276558838309567672770369307) (by decide +kernel)
theorem h350x : st 283 350 = (1034557031637690248387703603674760717323684716350335694986,1673948915425928395820833490444369671292729981774555283619) ∧ ∀ j ≤ 350, b 283 j < 2*10^60 :=
  stepRecord h349x (fThree 15 3361457 29293108516375993033361817529485046458078260971071) (by decide +kernel)
theorem h351x : st 283 351 = (1673948915425928395820833490444369671292729981774555283619,2708505947063618644208537094119130388616414698124890978605) ∧ ∀ j ≤ 351, b 283 j < 2*10^60 :=
  stepRecord h350x (fThree 1 1 300945105229290960467615232679903376512934966458321219843) (by decide +kernel)
theorem h352x : st 283 352 = (2708505947063618644208537094119130388616414698124890978605,4382454862489547040029370584563500059909144679899446262224) ∧ ∀ j ≤ 352, b 283 j < 2*10^60 :=
  stepRecord h351x (fThree 0 0 1095613715622386760007342646140875014977286169974861565554) (by decide +kernel)
theorem h353x : st 283 353 = (4382454862489547040029370584563500059909144679899446262224,7090960809553165684237907678682630448525559378024337240829) ∧ ∀ j ≤ 353, b 283 j < 2*10^60 :=
  stepRecord h352x (cofactor 501 14097337593545061002461049062987336875796340711778006441 (witness (by decide +kernel))) (by decide +kernel)
theorem h354x : st 283 354 = (7090960809553165684237907678682630448525559378024337240829,11473415672042712724267278263246130508434704057923783503053) ∧ ∀ j ≤ 354, b 283 j < 2*10^60 :=
  stepRecord h353x (fThree 161 340917 206468554708643487113463420844350583257209020539047) (by decide +kernel)
theorem h355x : st 283 355 = (11473415672042712724267278263246130508434704057923783503053,18564376481595878408505185941928760956960263435948120743882) ∧ ∀ j ≤ 355, b 283 j < 2*10^60 :=
  stepRecord h354x (fThree 0 1 3094062746932646401417530990321460159493377239324686790645) (by decide +kernel)
theorem h356x : st 283 356 = (18564376481595878408505185941928760956960263435948120743882,30037792153638591132772464205174891465394967493871904246935) ∧ ∀ j ≤ 356, b 283 j < 2*10^60 :=
  stepRecord h355x (fThree 3 29 193792207442829620211435252936612203002548177379818737075) (by decide +kernel)
theorem h357x : st 283 357 = (30037792153638591132772464205174891465394967493871904246935,48602168635234469541277650147103652422355230929820024990817) ∧ ∀ j ≤ 357, b 283 j < 2*10^60 :=
  stepRecord h356x (fThree 345 345 403642324371388098408571204370966060862188299295069511) (by decide +kernel)
theorem h358x : st 283 358 = (48602168635234469541277650147103652422355230929820024990817,78639960788873060674050114352278543887750198423691929237752) ∧ ∀ j ≤ 358, b 283 j < 2*10^60 :=
  stepRecord h357x (fThree 0 0 19659990197218265168512528588069635971937549605922982309436) (by decide +kernel)
theorem h359x : st 283 359 = (78639960788873060674050114352278543887750198423691929237752,127242129424107530215327764499382196310105429353511954228569) ∧ ∀ j ≤ 359, b 283 j < 2*10^60 :=
  stepRecord h358x (fThree 1 15 2494943714198186866967211068615337182551086850068861847617) (by decide +kernel)
theorem h360x : st 283 360 = (127242129424107530215327764499382196310105429353511954228569,131) ∧ ∀ j ≤ 360, b 283 j < 2*10^60 :=
  stepRecord h359x (fTwo pv pr235x) (by decide +kernel)
theorem h361x : st 283 361 = (131,127242129424107530215327764499382196310105429353511954228700) ∧ ∀ j ≤ 361, b 283 j < 2*10^60 :=
  stepRecord h360x (fThree 0 0 31810532356026882553831941124845549077526357338377988557173) (by decide +kernel)
theorem h362x : st 283 362 = (127242129424107530215327764499382196310105429353511954228700,127242129424107530215327764499382196310105429353511954228831) ∧ ∀ j ≤ 362, b 283 j < 2*10^60 :=
  stepRecord h361x (cofactor 77 1610659866127943420447186892397242991267157333588758914287 (witness (by decide +kernel))) (by decide +kernel)
theorem h363x : st 283 363 = (127242129424107530215327764499382196310105429353511954228831,254484258848215060430655528998764392620210858707023908457531) ∧ ∀ j ≤ 363, b 283 j < 2*10^60 :=
  stepRecord h362x (fThree 1 5 12118298040391193353840739476131637743819564700334471831309) (by decide +kernel)
theorem h364x : st 283 364 = (254484258848215060430655528998764392620210858707023908457531,381726388272322590645983293498146588930316288060535862686362) ∧ ∀ j ≤ 364, b 283 j < 2*10^60 :=
  stepRecord h363x (fThree 0 2657 71780065489342344987962259025601088554027132015896175757) (by decide +kernel)
theorem h365x : st 283 365 = (381726388272322590645983293498146588930316288060535862686362,636210647120537651076638822496910981550527146767559771143893) ∧ ∀ j ≤ 365, b 283 j < 2*10^60 :=
  stepRecord h364x (fThree 45 25422711 532452879723949286521891900780714240669087157703761) (by decide +kernel)
theorem h366x : st 283 366 = (636210647120537651076638822496910981550527146767559771143893,1017937035392860241722622115995057570480843434828095633830255) ∧ ∀ j ≤ 366, b 283 j < 2*10^60 :=
  stepRecord h365x (fThree 3 81 2452860326247856004150896665048331495134562493561676226095) (by decide +kernel)
theorem h367x : st 283 367 = (1017937035392860241722622115995057570480843434828095633830255,1654147682513397892799260938491968552031370581595655404974148) ∧ ∀ j ≤ 367, b 283 j < 2*10^60 :=
  stepRecord h366x (fThree 0 0 413536920628349473199815234622992138007842645398913851243535) (by decide +kernel)
theorem h368x : st 283 368 = (1654147682513397892799260938491968552031370581595655404974148,2672084717906258134521883054487026122512214016423751038804403) ∧ ∀ j ≤ 368, b 283 j < 2*10^60 :=
  stepRecord h367x (fThree 15 15 9245967882028574859937311607221543676512851267902252729425) (by decide +kernel)

theorem record : 2*10^60 < b 283 369 ∧ ∀ j < 369, b 283 j < 2*10^60 := by
  constructor
  · rw [b,show 369 = (368:ℕ)+1 by decide,st,h368x.1]
    exact (by decide +kernel : 2*10^60 < 2672084717906258134521883054487026122512214016423751038804403)
  · exact fun j hj => h368x.2 j (by omega)

theorem delay {N p : ℕ} (hp : 0 < p) (h : ∀ m ≥ N, b 283 (m+p) = b 283 m) :
    369 < N+p := by
  by_contra! small
  have e := h (369-p) (by omega)
  rw [Nat.sub_add_cancel (by omega : p≤369)] at e
  have v := record.2 (369-p) (by omega)
  exact (Nat.ne_of_lt (v.trans record.1)) e.symm


lemma coprime_state (i : ℕ) : (st 283 i).1.Coprime (st 283 i).2 := by
  induction i with
  | zero =>
    rw [initial]
    decide +kernel
  | succ i ih =>
    rw [st]
    apply Nat.Coprime.of_dvd_right (b₂:=(st 283 i).1+(st 283 i).2)
    · change f _ ∣ _
      unfold f
      split
      · exact Nat.minFac_dvd _
      · exact dvd_refl _
    · exact Nat.coprime_add_self_right.mpr ih.symm

lemma drop_prime {x : ℕ} (big : 100 < x) (lo : f x ≤ 100) : (f x).Prime := by
  unfold f at lo ⊢
  split
  case isFalse h => rw [if_neg h] at lo;omega
  exact Nat.minFac_prime (by omega)


/-- At the first visit to the square both entries must be distinct
primes. The previous state is outside it and shares one coordinate. -/
lemma first_visit (v : ∃ m : ℕ, (st 283 m).1 ≤ 100 ∧ (st 283 m).2 ≤ 100) :
    ∃ m : ℕ, (st 283 m).1 ≤ 100 ∧ (st 283 m).2 ≤ 100 ∧
      (st 283 m).1.Prime ∧ (st 283 m).2.Prime ∧ (st 283 m).1 ≠ (st 283 m).2 := by
  classical
  obtain ⟨m,hm,prior⟩ : ∃ m : ℕ, ((st 283 m).1 ≤ 100 ∧ (st 283 m).2 ≤ 100) ∧
      ∀ i < m, ¬ ((st 283 i).1 ≤ 100 ∧ (st 283 i).2 ≤ 100) :=
    ⟨Nat.find v,Nat.find_spec v,fun _ h => Nat.find_min v h⟩
  have lo : 2 ≤ m := by
    by_contra! h
    have ha := hm.1
    interval_cases m
    · rw [initial] at ha
      exact absurd ha (by decide)
    · rw [show 1 = 0+1 from rfl, st, initial] at ha
      exact absurd ha (by decide)
  obtain ⟨i,hi⟩ : ∃ i, m=i+2 := ⟨m-2,by omega⟩
  have out := prior (i+1) (by omega)
  subst m
  refine ⟨i+2,hm.1,hm.2,?_⟩
  have hcop := coprime_state (i+2)
  rw [st] at hm hcop ⊢
  let x := (st 283 (i+1)).1
  let y := (st 283 (i+1)).2
  change y ≤ 100 ∧ f (x+y) ≤ 100 at hm
  change ¬ (x ≤ 100 ∧ y ≤ 100) at out
  have large : 100 < x := by omega
  have py : y.Prime := by
    have eq : y = f ((st 283 i).1 + x) := by unfold x y; rw [st]
    rw [eq]
    exact drop_prime (by omega) (eq ▸ hm.1)
  have pz := drop_prime (by omega : 100 < x+y) hm.2
  exact ⟨py,pz,(Nat.coprime_primes py pz).mp hcop⟩

/-- Descent for the particular 61-digit state reached after the certified prefix. -/
def H1 : Prop :=
  ∃ t : ℕ,
    let w := (fun v : ℕ × ℕ => (v.2,f (v.1+v.2)))^[t]
      (1654147682513397892799260938491968552031370581595655404974148,
       2672084717906258134521883054487026122512214016423751038804403)
    w.1 ≤ 100 ∧ w.2 ≤ 100

/-- The 600 ordered pairs of distinct primes in the square. -/
def H2 : Prop :=
  ∀ p q : ℕ, p ≤ 100 → q ≤ 100 → p.Prime → q.Prime → p ≠ q →
    ∃ m : ℕ, (fun v : ℕ × ℕ => (v.2, f (v.1+v.2)))^[m] (p,q) = (2,3)

theorem main : H1 → H2 → OMA.R_oeis_a221218_R3_H2_R1_H1_R1.H2 := by
  rintro ⟨t,ht⟩ basin
  have v : ∃ m : ℕ, (st 283 m).1 ≤ 100 ∧ (st 283 m).2 ≤ 100 := by
    refine ⟨368+t,?_⟩
    rw [advance,h368x.1]
    exact ht
  obtain ⟨m,l,r,p,q,ne⟩ := first_visit v
  obtain ⟨j,hj⟩ := basin _ _ l r p q ne
  have hit : st 283 (m+j) = (2,3) := by rw [advance];exact hj
  have path : ∃ a : ℕ, (fun v : ℕ × ℕ => (v.2,f (v.1+v.2)))^[a]
      (Nat.nth Nat.Prime (283-1),Nat.nth Nat.Prime 283) = (2,3) := by
    refine ⟨m+j,?_⟩
    rw [← Nat.zero_add (m+j),advance,st] at hit
    exact hit
  obtain ⟨N,hN⟩ := period (n:=283) path
  exact ⟨N,36,by decide,hN⟩

end OMA.R_oeis_a221218_R3_H2_R1_H1_R1_H2_R1
