import OMAReductions.R_mse_2751881_R3_H2_R1_H2_R1

-- Credit: @PythonProgrammer77
-- Source: https://math.stackexchange.com/questions/2751881
-- The sieve conditions and four-cube reduction are due to @jmillertasirio.

/-!
We can avoid factoring the large P in every row. We give a square root
of 2 modulo P, so every odd prime dividing P splits. The much smaller
d is factored explicitly. All order tests use at most nine binary steps.
-/

namespace FourCubeTable

private def u : Zsqrtd 2 := ⟨3,2⟩

private def pell : ℕ → ℕ → ℕ × ℕ
  | 0, _ => (1,0)
  | s+1,n =>
    let (x,y) := pell s (n/2)
    let a := x*x + 2*y*y
    let b := 2*x*y
    if n%2=0 then (a,b) else (17*a+24*b, 12*a+17*b)

private theorem pell_spec (s n : ℕ) (hn : n < 2^s) :
    u^(2*n) = ⟨(pell s n).1,(pell s n).2⟩ := by
  induction s generalizing n with
  | zero =>
    have : n=0 := by simpa using hn
    subst n
    rfl
  | succ s ih =>
    rw [pow_succ] at hn
    have e : 2*n = 2*(n/2)+2*(n/2)+2*(n%2) := by omega
    rw [e,pow_add,pow_add,ih _ (by omega)]
    rw [pell]
    cases pell s (n/2) with
    | mk x y =>
      rcases (show n%2=0 ∨ n%2=1 by omega) with h|h <;>
        rw [h] <;> ext <;>
        norm_num [u,pow_two,Zsqrtd.re_mul,Zsqrtd.im_mul] <;> ring

private def test (q d p : ℕ) := ¬ (q:ℤ) ∣ (u^(2*(d/p))).im

private theorem order {q d p : ℕ} (h : d/p<512 ∧ ¬q ∣ (pell 9 (d/p)).2) :
    test q d p := by
  unfold test
  rw [pell_spec 9 _ h.1]
  exact fun hd => h.2 (Int.natCast_dvd_natCast.mp hd)

private def every (f : ℕ → Prop) (m : ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → p ∣ m → f p

private theorem atom {f : ℕ → Prop} (m : ℕ) (h : m.Prime) (e : f m) : every f m := by
  intro p hp hd
  rwa [((Nat.dvd_prime h).mp hd).resolve_left hp.ne_one]

private theorem combine {f : ℕ → Prop} {a b : ℕ} (ha : every f a) (hb : every f b) :
    every f (a*b) := by
  intro p hp h
  exact (hp.dvd_mul.mp h).elim (ha p hp) (hb p hp)

private def row (t : ℕ) : Prop :=
    ∃ q d P : ℕ, q.Prime ∧ t^2*q^6=8*t^2-1+54*P ∧
      ((q%8=5 ∧ 2*d=q+1) ∨ (q%8=7 ∧ 2*d=q-1)) ∧
      (IsSquare (P:ZMod q) ∧ (P:ZMod q)≠0) ∧
      (∀ p ∈ d.primeFactors, ¬ (q:ℤ) ∣ ((⟨3,2⟩:Zsqrtd 2)^(2*(d/p))).im) ∧
      (∀ p ∈ P.primeFactors, p%8=3 ∨ p%8=5 → Even (padicValNat p P))

private theorem certify (t q d P r z : ℕ) (hq : q.Prime)
    (h : t^2*q^6=8*t^2-1+54*P ∧
        ((q%8=5 ∧ 2*d=q+1) ∨ (q%8=7 ∧ 2*d=q-1)) ∧
        P%q=(r*r)%q ∧ ¬q ∣ P ∧ 2%P=(z*z)%P)
    (checks : every (test q d) d) : row t := by
  obtain ⟨he,hd,hr,hn,hz⟩ := h
  refine ⟨q,d,P,hq,he,hd,⟨⟨r,?_⟩,?_⟩,?_,?_⟩
  · rw [← Nat.cast_mul]
    exact (ZMod.natCast_eq_natCast_iff _ _ _).mpr hr
  · exact fun h0 => hn ((ZMod.natCast_eq_zero_iff _ _).mp h0)
  · intro p hp
    obtain ⟨pp,dv,_⟩ := Nat.mem_primeFactors.mp hp
    exact checks p pp dv
  · intro p hp hbad
    obtain ⟨pp,dv,_⟩ := Nat.mem_primeFactors.mp hp
    have : Fact p.Prime := ⟨pp⟩
    have sq : IsSquare (2 : ZMod p) := by
      refine ⟨z,?_⟩
      rw [← Nat.cast_mul, ← Nat.cast_ofNat (R := ZMod p) (n:=2)]
      exact (ZMod.natCast_eq_natCast_iff _ _ _).mpr (Nat.ModEq.of_dvd dv hz)
    have := (ZMod.exists_sq_eq_two_iff (by omega : p ≠ 2)).mp sq
    omega

private theorem row313 : row 313 :=
  certify 313 1559 779 26047833453986131330007
    593 1922981607896625193562 (by norm_num) (by decide +kernel)
    (combine (atom 19 (by norm_num) (order (by decide +kernel)))
      (atom 41 (by norm_num) (order (by decide +kernel))))

private theorem row317 : row 317 :=
  certify 317 2389 1195 345956634113368640712367
    546 125140131258900318014101 (by norm_num) (by decide +kernel)
    (combine (atom 5 (by norm_num) (order (by decide +kernel)))
      (atom 239 (by norm_num) (order (by decide +kernel))))

private theorem row331 : row 331 :=
  certify 331 1237 619 7269096352449839417303
    123 1179711101731529566083 (by norm_num) (by decide +kernel)
    (atom 619 (by norm_num) (order (by decide +kernel)))

private theorem row335 : row 335 :=
  certify 335 47 23 22401804433319
    10 9432684452273 (by norm_num) (by decide +kernel)
    (atom 23 (by norm_num) (order (by decide +kernel)))

private theorem row349 : row 349 :=
  certify 349 557 279 67357857553444965223
    137 4357879654122710210 (by norm_num) (by decide +kernel)
    (combine (atom 3 (by norm_num) (order (by decide +kernel)))
      (combine (atom 3 (by norm_num) (order (by decide +kernel)))
      (atom 31 (by norm_num) (order (by decide +kernel)))))

private theorem row353 : row 353 :=
  certify 353 359 179 4939947602386203487
    11 1444710443441988923 (by norm_num) (by decide +kernel)
    (atom 179 (by norm_num) (order (by decide +kernel)))

private theorem row367 : row 367 :=
  certify 367 2711 1355 990183018942985157346367
    917 475642919309092769886462 (by norm_num) (by decide +kernel)
    (combine (atom 5 (by norm_num) (order (by decide +kernel)))
      (atom 271 (by norm_num) (order (by decide +kernel))))

private theorem row371 : row 371 :=
  certify 371 653 327 197621024790719809303
    121 49714983043504588490 (by norm_num) (by decide +kernel)
    (combine (atom 3 (by norm_num) (order (by decide +kernel)))
      (atom 109 (by norm_num) (order (by decide +kernel))))

private theorem row385 : row 385 :=
  certify 385 31 15 2436115406119
    14 1195308140796 (by norm_num) (by decide +kernel)
    (combine (atom 3 (by norm_num) (order (by decide +kernel)))
      (atom 5 (by norm_num) (order (by decide +kernel))))

private theorem row389 : row 389 :=
  certify 389 2221 1111 336354152835695773195231
    773 25727656234490305038575 (by norm_num) (by decide +kernel)
    (combine (atom 11 (by norm_num) (order (by decide +kernel)))
      (atom 101 (by norm_num) (order (by decide +kernel))))

private theorem row403 : row 403 :=
  certify 403 2069 1035 235927886092894788952127
    652 106894340085824848048280 (by norm_num) (by decide +kernel)
    (combine (atom 3 (by norm_num) (order (by decide +kernel)))
      (combine (atom 3 (by norm_num) (order (by decide +kernel)))
      (combine (atom 5 (by norm_num) (order (by decide +kernel)))
      (atom 23 (by norm_num) (order (by decide +kernel))))))

private theorem row407 : row 407 :=
  certify 407 10799 5399 4865150794180862953388799727
    1019 1098925559860068139239014793 (by norm_num) (by decide +kernel)
    (atom 5399 (by norm_num) (order (by decide +kernel)))

private theorem row421 : row 421 :=
  certify 421 709 355 416915309355070464151
    299 77945468035296615634 (by norm_num) (by decide +kernel)
    (combine (atom 5 (by norm_num) (order (by decide +kernel)))
      (atom 71 (by norm_num) (order (by decide +kernel))))

private theorem row425 : row 425 :=
  certify 425 10247 5123 3872260067080512739680964919
    1404 1743680770059601305958053924 (by norm_num) (by decide +kernel)
    (combine (atom 47 (by norm_num) (order (by decide +kernel)))
      (atom 109 (by norm_num) (order (by decide +kernel))))

private theorem row439 : row 439 :=
  certify 439 167 83 77416602422449783
    75 24853454133357986 (by norm_num) (by decide +kernel)
    (atom 83 (by norm_num) (order (by decide +kernel)))

private theorem row443 : row 443 :=
  certify 443 1069 535 5423503488955884802207
    94 2024651883366476509207 (by norm_num) (by decide +kernel)
    (combine (atom 5 (by norm_num) (order (by decide +kernel)))
      (atom 107 (by norm_num) (order (by decide +kernel))))

private theorem row457 : row 457 :=
  certify 457 431 215 24791468997450027407
    92 8422087125112019038 (by norm_num) (by decide +kernel)
    (combine (atom 5 (by norm_num) (order (by decide +kernel)))
      (atom 43 (by norm_num) (order (by decide +kernel))))

private theorem row461 : row 461 :=
  certify 461 829 415 1277424596855451087431
    52 494243412309592790259 (by norm_num) (by decide +kernel)
    (combine (atom 5 (by norm_num) (order (by decide +kernel)))
      (atom 83 (by norm_num) (order (by decide +kernel))))

private theorem row475 : row 475 :=
  certify 475 317 159 4239835752501019919
    120 2066853886039764614 (by norm_num) (by decide +kernel)
    (combine (atom 3 (by norm_num) (order (by decide +kernel)))
      (atom 53 (by norm_num) (order (by decide +kernel))))

private theorem row479 : row 479 :=
  certify 479 383 191 13411270150147197863
    55 1064108621060674548 (by norm_num) (by decide +kernel)
    (atom 191 (by norm_num) (order (by decide +kernel)))

private theorem row493 : row 493 :=
  certify 493 3469 1735 7843788553306092377492407
    1515 595173573070329769037638 (by norm_num) (by decide +kernel)
    (combine (atom 5 (by norm_num) (order (by decide +kernel)))
      (atom 347 (by norm_num) (order (by decide +kernel))))

private theorem row497 : row 497 :=
  certify 497 2351 1175 772386709767458786118247
    962 123437686771732363917109 (by norm_num) (by decide +kernel)
    (combine (atom 5 (by norm_num) (order (by decide +kernel)))
      (combine (atom 5 (by norm_num) (order (by decide +kernel)))
      (atom 47 (by norm_num) (order (by decide +kernel)))))

private theorem row511 : row 511 :=
  certify 511 127 63 20289454284341063
    9 6820785853425724 (by norm_num) (by decide +kernel)
    (combine (atom 3 (by norm_num) (order (by decide +kernel)))
      (combine (atom 3 (by norm_num) (order (by decide +kernel)))
      (atom 7 (by norm_num) (order (by decide +kernel)))))

private theorem row515 : row 515 :=
  certify 515 613 307 260605480943908752319
    291 59475962669287964715 (by norm_num) (by decide +kernel)
    (atom 307 (by norm_num) (order (by decide +kernel)))

private theorem row529 : row 529 :=
  certify 529 1847 923 205740104880090238467103
    469 21252266274457561515507 (by norm_num) (by decide +kernel)
    (combine (atom 13 (by norm_num) (order (by decide +kernel)))
      (atom 71 (by norm_num) (order (by decide +kernel))))

private theorem row533 : row 533 :=
  certify 533 509 255 91488678023541150047
    92 21321690540240758331 (by norm_num) (by decide +kernel)
    (combine (atom 3 (by norm_num) (order (by decide +kernel)))
      (combine (atom 5 (by norm_num) (order (by decide +kernel)))
      (atom 17 (by norm_num) (order (by decide +kernel)))))

private theorem row547 : row 547 :=
  certify 547 941 471 3846968528386658256487
    14 506219091812883026601 (by norm_num) (by decide +kernel)
    (combine (atom 3 (by norm_num) (order (by decide +kernel)))
      (atom 157 (by norm_num) (order (by decide +kernel))))

private theorem row551 : row 551 :=
  certify 551 151 75 66645544669401911
    40 21567374803655987 (by norm_num) (by decide +kernel)
    (combine (atom 3 (by norm_num) (order (by decide +kernel)))
      (combine (atom 5 (by norm_num) (order (by decide +kernel)))
      (atom 5 (by norm_num) (order (by decide +kernel)))))

private theorem row565 : row 565 :=
  certify 565 37 19 15167481673319
    8 1707667165761 (by norm_num) (by decide +kernel)
    (atom 19 (by norm_num) (order (by decide +kernel)))

private theorem row569 : row 569 :=
  certify 569 431 215 38432124616749030751
    102 596768261340458365 (by norm_num) (by decide +kernel)
    (combine (atom 5 (by norm_num) (order (by decide +kernel)))
      (atom 43 (by norm_num) (order (by decide +kernel))))

private theorem row583 : row 583 :=
  certify 583 1559 779 90369117423285857685847
    386 44370661192268042789510 (by norm_num) (by decide +kernel)
    (combine (atom 19 (by norm_num) (order (by decide +kernel)))
      (atom 41 (by norm_num) (order (by decide +kernel))))

private theorem row587 : row 587 :=
  certify 587 661 331 532220010971467192727
    67 162982187184808641483 (by norm_num) (by decide +kernel)
    (atom 331 (by norm_num) (order (by decide +kernel)))

end FourCubeTable

open FourCubeTable in
theorem OMA.solution : OMA.R_mse_2751881_R3_H2_R1_H2_R1.H1 := by
  intro t hlo hhi hr ho
  change row t
  obtain ⟨k, hk⟩ : ∃ k : Fin 16, t=313+18*k.val ∨ t=317+18*k.val := by
    refine ⟨⟨t/18-17,by omega⟩,?_⟩
    simp only
    omega
  fin_cases k <;> rcases hk with h|h <;> subst t
  · exact row313
  · exact row317
  · exact row331
  · exact row335
  · exact row349
  · exact row353
  · exact row367
  · exact row371
  · exact row385
  · exact row389
  · exact row403
  · exact row407
  · exact row421
  · exact row425
  · exact row439
  · exact row443
  · exact row457
  · exact row461
  · exact row475
  · exact row479
  · exact row493
  · exact row497
  · exact row511
  · exact row515
  · exact row529
  · exact row533
  · exact row547
  · exact row551
  · exact row565
  · exact row569
  · exact row583
  · exact row587
