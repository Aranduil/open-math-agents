import OMAReductions.R_oeis_a174161_R1_H2_R1

-- Step oeis-a174161.R1.H2.R1.H1
-- Credit: @PythonProgrammer77
-- Source: https://oeis.org/A174161/b174161.txt (candidate terms by Ivan Neretin)
-- Uses the attained-minimum lemmas of @Brean0 from the parent reduction.

open OMA.S_oeis_a174161 OMA.R_oeis_a174161_R1

namespace MultiplierGaps

/-!
Let B be the product of the old primes. A rejected value 2jx-1 divides
B^6 in the range checked here. For the chosen multiplier, remove its
gcd with B^6. A divisor p of the rest is its least prime factor if no
prime below p and at most the square root divides the rest. A factorial
gcd checks that last condition. We also check p does not divide B.

Thus each row determines both minima. The exponent six is just a witness
for this finite range. Soundness does not require any smoothness assumption.
-/

private lemma old {p : ℕ} {l : List ℕ} (hp : p.Prime) (hl : ∀ q ∈ l, Nat.Prime q)
    (hd : p ∣ l.prod ^ 6) : p ∈ l := by
  have h := hp.dvd_of_dvd_pow hd
  clear hd
  induction l with
  | nil => exact (hp.not_dvd_one h).elim
  | cons a l ih =>
    rw [List.prod_cons] at h
    rcases hp.dvd_mul.mp h with h | h
    · have e := ((hl a (by simp)).dvd_iff_eq hp.ne_one).mp h
      exact List.mem_cons.mpr (.inl e.symm)
    · exact List.mem_cons.mpr (.inr (ih (fun q hq => hl q (List.mem_cons_of_mem _ hq)) h))

private lemma mem_dvd {p : ℕ} {l : List ℕ} (h : p ∈ l) : p ∣ l.prod := by
  induction l with
  | nil => simp at h
  | cons a l ih =>
    rw [List.prod_cons]
    rcases List.mem_cons.mp h with rfl | h
    · exact dvd_mul_right _ _
    · exact dvd_mul_of_dvd_right (ih h) _

private lemma least {p b : ℕ} (hb : 1 < b) (hp : 2 ≤ p) (hd : p ∣ b)
    (hg : b.gcd (min (p-1) b.sqrt).factorial = 1) : b.minFac = p := by
  apply le_antisymm (Nat.minFac_le_of_dvd hp hd)
  by_contra! h
  have hnp : ¬ b.Prime := by
    intro hpr
    rw [hpr.minFac_eq] at h
    exact (Nat.not_lt_of_ge (Nat.le_of_dvd (by omega) hd)) h
  have hq := Nat.minFac_prime (ne_of_gt hb)
  have hs : b.minFac ≤ b.sqrt := Nat.le_sqrt.mpr (by
    simpa only [pow_two] using Nat.minFac_sq_le_self (by omega : 0 < b) hnp)
  apply hq.not_dvd_one
  rw [← hg]
  exact Nat.dvd_gcd (Nat.minFac_dvd _) (Nat.dvd_factorial hq.pos (le_min (by omega) hs))

private abbrev Row (B x m p : ℕ) : Prop :=
  let z := 2*m*x-1
  let b := z / z.gcd (B^6)
  1 ≤ m ∧ (∀ j : Fin m, 1 ≤ j.val → 2*j.val*x-1 ∣ B^6) ∧
  1 < b ∧ 2 ≤ p ∧ p ∣ b ∧ b.gcd (min (p-1) b.sqrt).factorial = 1 ∧ ¬ p ∣ B

private lemma step {l : List ℕ} {m p : ℕ} (hl : ∀ q ∈ l, Nat.Prime q)
    (hx : (l.headD 0).Prime) (h : Row l.prod (l.headD 0) m p) :
    kmin l = m ∧ OMA.S_oeis_a174161.next l = p := by
  let z := 2*m*l.headD 0-1
  let g := z.gcd (l.prod^6)
  let b := z / g
  obtain ⟨hm, early, hb, hp, hpb, hg, hnew⟩ := h
  have e : b.minFac = p := least hb hp hpb hg
  have hprime : p.Prime := e ▸ Nat.minFac_prime (ne_of_gt hb)
  have hmem : p ∉ l := fun h => hnew (mem_dvd h)
  have fac : g * b = z := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
  have hdz : p ∣ z := fac ▸ dvd_mul_of_dvd_right hpb g
  have he : kmin l = m := by
    apply le_antisymm
    · exact Nat.sInf_le (s := {j : ℕ | 1 ≤ j ∧ ∃ q : ℕ, q.Prime ∧
        q ∣ 2*j*l.headD 0-1 ∧ q ∉ l}) ⟨hm, p, hprime, hdz, hmem⟩
    · by_contra! hlt
      obtain ⟨hk, q, hq, hqd, fresh⟩ := multiplier_spec l hx
      exact fresh (old hq hl (dvd_trans hqd (early ⟨_, hlt⟩ hk)))
  refine ⟨he, le_antisymm ?_ ?_⟩
  · unfold OMA.S_oeis_a174161.next
    rw [he]
    exact Nat.sInf_le (s := {q : ℕ | q.Prime ∧ q ∣ 2*m*l.headD 0-1 ∧ q ∉ l})
      ⟨hprime, hdz, hmem⟩
  · obtain ⟨hq, hd, fresh⟩ := next_spec l hx
    rw [he] at hd
    change OMA.S_oeis_a174161.next l ∣ z at hd
    rw [← fac] at hd
    rcases hq.dvd_mul.mp hd with h | h
    · exact (fresh (old hq hl (dvd_trans h (Nat.gcd_dvd_right _ _)))).elim
    · rw [← e]
      exact Nat.minFac_le_of_dvd hq.two_le h

private def accum (v : ℕ → ℕ) : ℕ → ℕ
  | 0 => 2
  | i+1 => v (i+1) * accum v i

private lemma replay {v m : ℕ → ℕ} (h0 : v 0 = 2)
    (rows : ∀ i : Fin 769, Row (accum v i.val) (v i.val) (m (i.val+2)) (v (i.val+1))) :
    ∀ n : ℕ, 2 ≤ n → n ≤ 770 → k n = m n := by
  have history (i : ℕ) (hi : i ≤ 769) :
      (terms i).headD 0 = v i ∧ (terms i).prod = accum v i ∧
      (∀ q ∈ terms i, Nat.Prime q) := by
    induction i with
    | zero => simp [terms, accum, h0, Nat.prime_two]
    | succ i ih =>
      obtain ⟨hx, hB, hl⟩ := ih (by omega)
      have hr : Row (accum v i) (v i) (m (i+2)) (v (i+1)) := rows ⟨i, hi⟩
      rw [← hx, ← hB] at hr
      have he := (step hl (heads_prime i) hr).2
      rw [terms, List.prod_cons, accum, hB]
      refine ⟨he, by rw [he], ?_⟩
      intro q hq
      rcases List.mem_cons.mp hq with rfl | hq
      · exact (next_spec _ (heads_prime i)).1
      · exact hl q hq
  intro n h h'
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' h
  obtain ⟨hx, hB, hl⟩ := history i (by omega)
  have hr : Row (accum v i) (v i) (m (i+2)) (v (i+1)) := rows ⟨i, by omega⟩
  rw [← hx, ← hB] at hr
  simpa only [k, Nat.add_sub_cancel] using (step hl (heads_prime i) hr).1

/-- First appearances of the first nine positive multipliers. -/
def hit (j : ℕ) := ([0,2,4,14,24,50,209,101,412,557][j]?).getD 0

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem dataChecked :
    ∃ v m : ℕ → ℕ, v 0 = 2 ∧
    (∀ i : Fin 769, Row (accum v i.val) (v i.val) (m (i.val+2)) (v (i.val+1))) ∧
    (∀ j : Fin 10, 1 ≤ j.val →
      2 ≤ hit j.val ∧ hit j.val ≤ 557 ∧ m (hit j.val) = j.val ∧
      ∀ i : Fin (hit j.val), 2 ≤ i.val → m i.val ≠ j.val) ∧
    (∀ i : Fin 770, 2 ≤ i.val → m i.val ≤ 9 ∧ (i.val ≤ 411 → m i.val ≤ 7)) ∧
    m 770 = 13 := by
  -- 26 bits per pair (term, multiplier), in blocks of 32.
  let codes : List ℕ := [
    0xd44000ef100059c8001c1100118c80011930000bc80003b200079d00003d100007c8000a320000a4800115100022c800139100027440004f2000404c0002b200002c4000112000034400007200005c80001d1000124400025100004c800005100000c4000020,
    0x1d444003a9200458c405fa1100bf444017e91002fd44005fb10023e48006bb20006bc80add530073e48015bb5001a154000a710003ec4005651000acc8000ad10006c44015251002a4c8002a530001c440011b200011c800059200010c40006530006944000d32,
    0x24ac80024b20014a4400295100052c80005310016b44002d7100110c4031032003104c0020b200020c4000c51002ca4c0094d300063500009510005d480028d30001b48000bf300037c4017f5200a7b4c006fd50002cc8002f930001fcc000e92000a04c0006b1,
    0x41c4007b51004d144009a320009a440060740003044000613002bb44047051008e0c8008e110058cc404db32004db44030911006124400c252005504c0038b200038c4004e140011144002232000224c0023b400176c800d2d70003c48000b5300025c8037013,
    0x2bbd441b5651036acc8036ad3002474c0018510033ac80033b100949c408209201861d000c31200249440049320004944005274002bcc8002bd1001b6440036d10006dd000a812001f844003f12000bd4c0027720033c44006791000cf5000137100074c80041b2,
    0x904800ab530007250003592000a0cc027c53001a84c00e5d3000994400133100073440048110d8c0441b181205148440a2911014525400821300056c40020930011a4c003ad40005844003731050a0440a141101428440285120078f4c019332001934c0010d1,
    0x22e4c8022e5300174480045d1027d0c8027d13001a8c4009f51006394400c732000c744007c91000f944001f32005f84c003fb60080b4c0055d300039480238f5002aac8002ab101102440aa17400550c8005512000ff500017f200077c8002575000a4cc003012,
    0x3af544075eb102c3848084a91010955c004bd100097c40038f100155c8006ad10042c440085910010b5000191100a60c800a6130006ec80230b200230d4002a1100054480064120012c44002591003d0c8003d12000b7440016f20012a4c000c72000a1c8003293,
    0x6736c8067375007bdd0003df100363442e285105c50c805c511039b2c8039b3600133c800fa12002ee48008cb20008cc80095920066d4c004492000cdd000067200087440010f30086cd8002cf3000d1c8004192000c4c40421910084346c37e51586fcc8586fd3,
    0x1d5c406317111ce244239c5104738c8047391097594412eb32012eb4c00c9d300f3dd00079f1002dbcc0db25101b64c801b6540096ac4083d740041ec4018b9100f73cc0715110f0cc441e199205a4cc805a4d3003c34c1d0112057035008285300570540022d2,
    0x807440100f7000dc480097730077e480526d30036f44006df2005954c003b94001bed00125330734a440e6955005c3c407ed32007ed5002b991005734400ae710098a440abb9202032c80203350026a500121d3000c15000427300a35440146b200146d002c093,
    0x87ec4032f920098ec80098f4002b04401ae32001ae480050b10138ac80138b105580440ab012020104404021100804540033520049c4800dd510167a488b14740458a5401bd1300128c800a6f20087a4c005a74016c94c00f31104642c804643202785d0013c34,
    0x188c40093510182b4c0d17740068be0001a31007fac888267404413500661d6041f2c8041f3202518c80251930018bc8007bb4001354c0040720014248003c710016acc0069d4003ed44007db20007dc8021e510043cc40a105101420c8014213000d6c80078d1,
    0x16f248044d7103c3c480b4b5101696c8016971062d4c8062d530041e4800c5b401aa44c011c360005ec80035530025c440179b200179c4008db2004fb500077980048dd40057710020cc82a263600e0cd42595530190e440321d500140d00122b200122d40015d1,
    0x7f9c402fdb300df548061b5103d114407a232007a24c00517207191440e323200e324802a97500331d0001994003254401f751003eec80625120a5e8c80a5e93006e9c80229120067b4400cf7100b5848022091004414400883300828440105110125b440b7911,
    0x937c8077d53004fe48086d11010da44021b55000d7d0003cb2007d2c8007d320913cc80913d30060d4c004096000ecd000d69106640c806641300442c8026591004cb54001eb105eb3440bd675021254c01619200424c80042511a95544352ab20352ad403fcd1,
    0x85e0540358d10217844042f1200c8d440191b200191c404831100906440120d100241c400d8b2022b44c01723200172440312d50013ac40076110049cc80049d201478d8006d32003d6c401709200451d40052f4001754400e951001d2c400af140dd38c80dd393,
    0x36334406c671028a6d0065a1100cb45400515400449c8999132099914c0666150028f50003d740020a480061f100e89d00074520032e44039411023c8c8023c990007f54008274008684405413200541441aee7400d7750014331007935000b5d1029314442f011,
    0x254e4c018df100953c802ea3306ae0440d5c1101ab844035711006ae4c016452014e0c407d45104e4b4409c974004e4c401d5d4002c0c802ecd3030c04809241201b6c4805245100a48c800a4920c034482409d15e99c491bcd512379ac82379b600bd34c0276b1,
    0x1cf9d000e7d10178b500235120069f50009ef6007a85401b911003724800a57600113d401b25200be04c007eb1002f84401db32001db4c0013d100164cc011a710069ec80da774006d3c8058c12010a4440214950077d480346d30022f48020c5700544440b3113,
    0x9444005cb1030844406109100c2144018432001844804d591009ab440135740009ac80227530072dd000397205019440a033404114c8041153002b64c001cf100195440032b1001304800d131004e744031091006214c0146f101c18c839f311073e6440e7cd1,
    0x374c5e6df321e6df4c14495135407504fe0b40c7b1d0063d9100c7b4c0299b200299c800d0130070b480da5d123d344bc748323c7484c284db600d6f4c008f5206f674c04a45102e6b4405cd74002e6c401169200343c402db52013ff4c00d5530008e4c009432,
    0x2968d4031b11006364400c6d3008cd440119b300811c4070f9212f9d4c0ca69405ee14c03f413002a2c8017b91002f74c009e3202338c40d35541ef4f4c14a3510ce614419cc32019cc4804d651009acc416fa5102df4c4283632028364c01acf1024dcc8024dd4,
    0x49f440c22120246644048cd100919dc007cd4008885801f492005ddd0002ef1009e6d0018c1100318480094950325f4c021951014fd4c045f740022fc400d1f3003d3c4016f730122e480368b200368c401475100cc944019932001994400ffd300b5350010fd2,
    0xfa1f4007378]
  let row (i : ℕ) := ((codes[i / 32]?).getD 0 >>> (26 * (i % 32))) % 67108864
  refine ⟨fun i => row i / 16, fun n => row (n-1) % 16, ?_, ?_, ?_⟩
  · decide +kernel +revert
  · unfold Row
    decide +kernel +revert
  · decide +kernel +revert

theorem firstHits {j : ℕ} (hj : 1 ≤ j) (hu : j ≤ 9) :
    2 ≤ hit j ∧ hit j ≤ 557 ∧ k (hit j) = j ∧ ∀ i, 2 ≤ i → i < hit j → k i ≠ j := by
  obtain ⟨v, m, h0, hr, hh, _⟩ := dataChecked
  have eq := replay h0 hr
  obtain ⟨ha, hb, hc, hd⟩ := hh ⟨j, by omega⟩ hj
  change 2 ≤ hit j at ha
  change hit j ≤ 557 at hb
  refine ⟨ha, hb, (eq _ ha (by omega)).trans hc, ?_⟩
  intro i h hi
  rw [eq i h (by omega)]
  exact hd ⟨i, hi⟩ h

theorem bounds :
    (∀ i, 2 ≤ i → i ≤ 769 → k i ≤ 9 ∧ (i ≤ 411 → k i ≤ 7)) ∧ k 770 = 13 := by
  obtain ⟨v, m, h0, hr, _, hs, he⟩ := dataChecked
  have eq := replay h0 hr
  refine ⟨?_, (eq 770 (by decide) (by decide)).trans he⟩
  intro i hi hu
  rw [eq i hi (by omega)]
  exact hs ⟨i, by omega⟩ hi

/-- Up to 411 one can use the fixed horizon 209. It is necessary already at n = 101. -/
theorem through411 {n j : ℕ} (hn : 2 ≤ n) (hu : n ≤ 411) (hj : 1 ≤ j) (hk : j ≤ k n) :
    ∃ i, 2 ≤ i ∧ i ≤ 209 ∧ k i = j := by
  have h7 := hk.trans ((bounds.1 n hn (by omega)).2 hu)
  obtain ⟨ha, _, hc, _⟩ := firstHits hj (by omega)
  have small : ∀ j : Fin 8, hit j.val ≤ 209 := by decide +kernel
  exact ⟨hit j, ha, small ⟨j, by omega⟩, hc⟩

theorem sharp209 :
    k 101 = 7 ∧ k 209 = 6 ∧ ∀ i, 2 ≤ i → i < 209 → k i ≠ 6 := by
  have h6 := firstHits (j := 6) (by decide) (by decide)
  have h7 := firstHits (j := 7) (by decide) (by decide)
  exact ⟨h7.2.2.1, h6.2.2⟩

theorem through769 {n j : ℕ} (hn : 2 ≤ n) (hu : n ≤ 769) (hj : 1 ≤ j) (hk : j ≤ k n) :
    ∃ i, 2 ≤ i ∧ i ≤ 557 ∧ k i = j := by
  obtain ⟨ha, hb, hc, _⟩ := firstHits hj (hk.trans (bounds.1 n hn hu).1)
  exact ⟨hit j, ha, hb, hc⟩

/-- At 770 a new gap opens. No witness at or before that index can fill it. -/
theorem gap770 : 10 ≤ k 770 ∧ ∀ i, 2 ≤ i → i ≤ 770 → k i ≠ 10 := by
  have he := bounds.2
  refine ⟨by omega, ?_⟩
  intro i hi hu
  by_cases g : i = 770
  · rw [g, he]; decide
  · have := (bounds.1 i hi (by omega)).1
    omega

end MultiplierGaps

theorem OMA.solution : OMA.R_oeis_a174161_R1_H2_R1.H1 := by
  intro n j hu hn hj hk
  obtain ⟨i, ha, _, hc⟩ := MultiplierGaps.through411 hn (by omega) hj hk
  exact ⟨i, ha, hc⟩
