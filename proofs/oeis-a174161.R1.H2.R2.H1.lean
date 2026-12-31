import OMAReductions.R_oeis_a174161_R1_H2_R2

-- Credit: @vavo

-- Product certificate and one-step soundness adapted from PythonProgrammer77,
-- https://github.com/lefttosolve2/open-math-agents/pull/407361
-- Uses the minimum specifications from Brean0's parent reduction.
-- Recomputed the 768 transitions independently by trial division.
open OMA.S_oeis_a174161 OMA.R_oeis_a174161_R1

namespace Prefix174161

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


private def history (v : ℕ → ℕ) : ℕ → ℕ
  | 0 => 2
  | i+1 => v (i+1) * history v i

-- Each term occupies 22 bits. Multiplier i is used at index i+2.
private def term (i : ℕ) := (0x7370049f40c221024664048cd00919c007cd00888401f49005ddc002ef009e6c018c1003184009490325f402195014fd4045f70022fc00d1f003d3c016f70122e40368b00368c0147500cc940199300199400ffd00b534010fd02968c031b100636400c6d008cd40119b00811c070f912f9d40ca6905ee1403f41002a2c017b9002f74009e302338c0d3551ef4f414a350ce61419cc3019cc404d65009acc16fa502df4c2836302836401acf024dcc024dd00374de6df31e6df4144953540744fe0b0c7b1c063d900c7b40299b00299c00d010070b40da5d23d347c74833c7484284db00d6f4008f506f67404a4502e6b405cd7002e6c0116900343c02db5013ff400d550008e400943000944005cb0308440610900c2140184300184404d59009ab4013570009ac022750072dc003970501940a03304114c04115002b64001cf0019540032b00130400d13004e74031090062140146f01c18c39f31073e640e7cd01cf9c00e7d0178b4023510069f4009ef007a8401b9100372400a5700113c01b2500be04007eb002f8401db3001db40013d00164c011a70069ec0da77006d3c058c1010a44021490077d40346d0022f4020c50054440b3110254e4018df00953c02ea306ae040d5c101ab8403571006ae401645014e0c07d4504e4b409c97004e4c01d5d002c0c02ecd030c040924101b6c40524500a48c00a490c03442409d5e99c51bcd52379ac2379b00bd340276b03633406c67028a6c065a100cb440051500449c99913099914066610028f4003d70020a40061f00e89c007450032e403941023c8c023c90007f400827008684054130054141aee700d7740143300793400b5d02931442f01085e040358d021784042f100c8d40191b00191c048310090640120d00241c00d8b022b44017230017240312d0013ac007610049cc0049d01478c006d3003d6c0170900451c0052f00175400e95001d2c00af10dd38c0dd3900937c077d5004fe4086d1010da4021b5000d7c003cb007d2c007d30913cc0913d0060d400409000ecc00d6906640c0664100442c02659004cb4001eb05eb340bd670212540161900424c004251a9554352ab0352ac03fcd007f9c02fdb00df54061b503d11407a23007a24005170719140e32300e32402a9700331c0019900325401f75003eec062510a5e8c0a5e9006e9c022910067b400cf700b5840220900441400883008284010510125b40b791016f24044d703c3c40b4b501696c01697062d4c062d50041e400c5b01aa44011c30005ec003550025c40179b00179c008db004fb4007790048dc005770020cc2a26300e0cc259550190e40321d00140c0122b00122c0015d00188c009350182b40d1770068bc001a3007fac882670441340661d041f2c041f302518c025190018bc007bb00135400407001424003c70016ac0069d003ed4007db0007dc021e50043cc0a10501420c01421000d6c0078d0087ec032f90098ec0098f002b0401ae3001ae40050b0138ac0138b0558040ab0102010404021008044003350049c400dd50167a48b1470458a401bd100128c00a6f0087a4005a7016c9400f3104642c0464302785c013c30080740100f000dc4009770077e40526d0036f4006df005954003b9001bec012530734a40e695005c3c07ed3007ed402b9900573400ae70098a40abb902032c020330026a40121d000c140042700a3540146b00146c02c09001d5c0631711ce24239c504738c0473909759412eb3012eb400c9d00f3dc0079f002dbc0db2501b64c01b650096ac083d70041ec018b900f73c071510f0cc41e19905a4cc05a4d003c341d011057034082850057040022d06736c06737007bdc003df0036342e28505c50c05c51039b2c039b300133c00fa1002ee4008cb0008cc009590066d400449000cdc000670008740010f0086cc002cf000d1c00419000c4c04219008436c37e5586fcc586fd03af54075eb02c384084a9010954004bd00097c0038f00155c006ad0042c4008590010b40019100a60c00a610006ec0230b00230c002a1000544006410012c400259003d0c003d1000b740016f0012a4000c7000a1c00329022e4c022e50017440045d027d0c027d1001a8c009f500639400c73000c74007c9000f94001f3005f84003fb0080b40055d0003940238f002aac002ab0110240aa1700550c00551000ff40017f00077c00257000a4c0030100090400ab500072400359000a0c027c5001a8400e5d00099400133000734004810d8c041b1810514840a2910145240082100056c002090011a4003ad00058400373050a040a141014284028510078f4019330019340010d02bbd41b565036acc036ad002474001850033ac0033b00949c0820901861c00c310024940049300049400527002bcc002bd001b640036d0006dc00a81001f84003f1000bd4002770033c400679000cf40013700074c0041b00041c007b5004d14009a30009a40060700030400061002bb404705008e0c008e10058cc04db3004db40309100612400c250055040038b00038c004e1001114002230002240023b00176c00d2d0003c4000b500025c037010024ac0024b0014a40029500052c000530016b4002d700110c031030031040020b00020c000c5002ca40094d000634000950005d40028d0001b4000bf00037c017f500a7b4006fd0002cc002f90001fc000e9000a040006b001d44003a900458c05fa100bf44017e9002fd4005fb0023e4006bb0006bc0add50073e4015bb001a14000a70003ec00565000acc000ad0006c401525002a4c002a50001c40011b00011c0005900010c00065000694000d30000d4000ef00059c001c100118c001190000bc0003b00079c0003d00007c000a30000a40011500022c001390002740004f0004040002b00002c000110000340000700005c0001d0001240002500004c0000500000c00002 >>> (22*i)) % 4194304
private def mult (i : ℕ) := (0x812117462414125313413132211121342511313123433213214311221111231241231444132232122363231141212333211111221142342142331112111312111414246512652311231312422152327133123111132111414232221222121263111415422354421421129541214414111511212111112321511226212541114232321154222233641232151153221125113211232122544112223221121131111212121232436231212485126531542511134812446222324322134122111232112241221211211522124532234312244172323123443151241111225434312431111211233413124141131122332435225411121262222223242136322111123112171112111412322512211221232232321231112111236332521142242253223423333111112115313341111123231112331211242121421114212321141221112141311211211123214123427232322112111123211334123231235233231121111112223255111211123122213121121232241222121123212122111211 >>> (4*i)) % 16
private def witness (j : ℕ) := ([0,2,4,14,24,50,209,101,412,557][j]?).getD 0

set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem certificate :
    (∀ i : Fin 768, mult i ≤ 9 ∧
      Row (history term i) (term i) (mult i) (term (i.val+1))) ∧
    (∀ j : Fin 10, 1 ≤ j.val → 2 ≤ witness j ∧ witness j ≤ 557 ∧
      mult (witness j - 2) = j.val) := by
  decide +kernel

private theorem correct (i : ℕ) (hi : i < 768) : k (i+2) = mult i := by
  have valid (n : ℕ) (hn : n < 768) :
      (terms n).prod = history term n ∧ (terms n).headD 0 = term n ∧
      (∀ p ∈ terms n, Nat.Prime p) := by
    induction n with
    | zero =>
      have h : term 0 = 2 := by decide +kernel
      simp [terms, history, h, Nat.prime_two]
    | succ n ih =>
      obtain ⟨hb, hx, hl⟩ := ih (by omega)
      have hr : Row (history term n) (term n) (mult n) (term (n+1)) :=
        (certificate.1 ⟨n, by omega⟩).2
      rw [← hb, ← hx] at hr
      have eq := (step hl (heads_prime n) hr).2
      rw [terms, List.prod_cons, history, hb]
      refine ⟨by rw [eq], eq, ?_⟩
      intro q hq
      rcases List.mem_cons.mp hq with rfl | hq
      · exact (next_spec _ (heads_prime n)).1
      · exact hl q hq
  obtain ⟨hb, hx, hl⟩ := valid i hi
  have hr : Row (history term i) (term i) (mult i) (term (i+1)) :=
    (certificate.1 ⟨i, hi⟩).2
  rw [← hb, ← hx] at hr
  simpa only [k, Nat.add_sub_cancel] using (step hl (heads_prime i) hr).1

end Prefix174161

open Prefix174161 in
theorem OMA.solution : OMA.R_oeis_a174161_R1_H2_R2.H1 := by
  constructor
  · intro n lo hi
    obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' lo
    rw [correct i (by omega)]
    exact (certificate.1 ⟨i, by omega⟩).1
  · intro j lo hi
    obtain ⟨ha, hb, hc⟩ := certificate.2 ⟨j, by omega⟩ lo
    change 2 ≤ witness j at ha
    change witness j ≤ 557 at hb
    refine ⟨witness j, ha, hb, ?_⟩
    exact (congrArg k (Nat.sub_add_cancel ha).symm).trans
      ((correct (witness j - 2) (by omega)).trans hc)
